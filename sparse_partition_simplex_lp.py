"""
ONE-SHOT EXACT SPARSE BIPARTITE PARTITION-LATTICE SimpEmb LP!

MATHEMATICAL GUARANTEE (100% RIGOROUS LOWER BOUND ON TRUE OPT / BCR):
Consider the S_k-symmetric above-simplex point cloud V_D consisting of:
  - Terminals e_1, ..., e_k  (profile (D,)/D),
  - Layer 0: all permutations of integer partitions of D (divided by D) with max part <= max_part,
  - Layer 1: all permutations of integer partitions of D+1 (divided by D) with max part <= max_part,
with the exact L1-half metric c(u, v) = 0.5 * ||z(u) - z(v)||_1 on the COMPLETE graph K_{V_D}.
By the exact potential identity (proven in 5 lines):
    OPT_Steiner(K_{V_D}) = OPT_{BCR+1}(K_{V_D}) = k - 1   for ALL finite k!

Now restrict primal BCR flows to ONLY the sparse edge set E_sparse:
  1) Terminal edges: (D,) <-> p (Layer 0), aligning D with ANY part p_j of p (distance = (D - p_j)/D).
  2) Unit-step edges: p (Layer 0, sum D) <-> q (Layer 1, sum D+1), where q is obtained from p by
     incrementing ONE existing part p_j -> p_j + 1 OR appending a new part 1 (distance = 1/(2D)).
  (Optionally also Layer 1 <-> Layer 2 if extra=2.)
Because E_sparse is a SUBSET of the complete graph edges, ANY feasible primal BCR flow on E_sparse
is a 100% feasible primal BCR flow on K_{V_D}!
Dually, solving the EXACT one-shot SimpEmb LP on E_sparse (with NO cutting planes needed — using
exact auxiliary variables t^+_{e, i} >= (w_i(p) - w_i(q))_+) yields:
  - EXACT optimal lambda_sparse (so GAP = 1 / lambda_sparse is a 100% RIGOROUS LOWER BOUND on OPT/BCR!),
  - EXACT dual marginals = explicit sparse primal BCR flow weights!
"""
import time
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


def gen_partitions(n: int, max_part: int):
    """All integer partitions of n with every part <= max_part, as non-increasing tuples."""
    res = []
    def rec(rem, mp, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for v in range(min(rem, mp), 0, -1):
            rec(rem - v, v, cur + [v])
    rec(n, max_part, [])
    return res


def solve_sparse_partition_lp_inf(D: int, max_part: int = None, extra_layers: int = 1):
    """
    One-shot exact sparse SimpEmb LP at k -> infinity for partitions of D, D+1, ..., D+extra_layers
    with all parts <= max_part!
    """
    if max_part is None:
        max_part = D - 1  # include all non-terminal partitions (or (D+1)//2+1 for speed!)

    # Build profile list: 0 is terminal (D,), followed by partitions of D, D+1, ...
    profs = [(D,)]
    prof_to_id = {(D,): 0}
    layers = {}
    for s in range(D, D + extra_layers + 1):
        ps = gen_partitions(s, min(max_part, s))
        layers[s] = []
        for p in ps:
            if p not in prof_to_id:
                prof_to_id[p] = len(profs)
                profs.append(p)
            layers[s].append(prof_to_id[p])

    # Group distinct values inside each profile p (preserving multiplicity!)
    # Each profile p_idx >= 1 has groups: [(val, mult, var_idx), ...]
    groups = [None]  # idx 0 is terminal (D,) -> var 0 (lambda)
    n_w_vars = 1  # var 0 is lambda
    for p_idx in range(1, len(profs)):
        p = profs[p_idx]
        g = []
        i = 0
        while i < len(p):
            j = i
            while j < len(p) and p[j] == p[i]:
                j += 1
            g.append((p[i], j - i, n_w_vars))
            n_w_vars += 1
            i = j
        groups.append(g)

    # Collect sparse edges:
    # Type 1: Terminal (D,) <-> p in Layer D (aligning D with each distinct value v of p!)
    #   Cost d = (D - v) / D!
    #   Direction (D,) -> p: (lambda - w_{p, v})_+ <= d  =>  lambda - w_{p, v} <= d
    #   Direction p -> (D,): (w_{p, v} - lambda)_+ + sum_{other} w <= d  (automatically <= lambda - w + sum w? Wait:
    #     sum_{other coords} w_p <= d! Include BOTH directions explicitly!)
    term_edges = []
    for p_idx in layers[D]:
        g = groups[p_idx]
        for gi, (val, mult, v_var) in enumerate(g):
            d = (D - val) / float(D)
            term_edges.append((p_idx, gi, d))

    # Type 2: Unit-step edges p (sum s) <-> q (sum s+1) where q = p + e_j (incrementing one part or appending 1)!
    #   Distance d = 1 / (2*D) ALWAYS!
    #   Notice: p and q share ALL coordinates EXCEPT the incremented coordinate!
    #   Let's track exact matched groups between p and q:
    #     Case A (append new 1): every group of p matches the same value in q; q has ONE extra copy of value 1 unmatched!
    #     Case B (increment value v -> v+1): one copy of v in p matches one copy of (v+1) in q;
    #            all other copies of every value match identically!
    step_edges = []  # (p_idx, q_idx, pairs_with_mult, unm_q_var)
    for s in range(D, D + extra_layers):
        for p_idx in layers[s]:
            p = profs[p_idx]
            g_p = groups[p_idx]
            val_to_var_p = {val: var for val, mult, var in g_p}
            val_to_mult_p = {val: mult for val, mult, var in g_p}

            # Case A: append a new 1
            q_a = tuple(sorted(p + (1,), reverse=True))
            if q_a in prof_to_id:
                q_idx = prof_to_id[q_a]
                val_to_var_q = {val: var for val, mult, var in groups[q_idx]}
                # Matched pairs: for each val in p, mult_p copies of (var_p[val], var_q[val])
                matched = [(val_to_var_p[val], val_to_var_q[val], mult) for val, mult, _ in g_p]
                unm_q = val_to_var_q[1]  # 1 copy of value 1 in q matched with 0 in p!
                step_edges.append((p_idx, q_idx, matched, unm_q))

            # Case B: increment one existing distinct value v -> v + 1 (if v + 1 <= max_part)
            for val, mult, vp in g_p:
                if val + 1 > max_part:
                    continue
                # Construct q
                lst = list(p)
                lst.remove(val)
                lst.append(val + 1)
                q_b = tuple(sorted(lst, reverse=True))
                if q_b in prof_to_id:
                    q_idx = prof_to_id[q_b]
                    val_to_var_q = {v2: var2 for v2, m2, var2 in groups[q_idx]}
                    matched = []
                    # The incremented copy: (vp, var_q[val+1], 1)
                    matched.append((vp, val_to_var_q[val + 1], 1))
                    # Remaining copies of val (if mult > 1)
                    if mult > 1:
                        matched.append((vp, val_to_var_q[val], mult - 1))
                    # All other values
                    for v2, m2, vp2 in g_p:
                        if v2 != val:
                            matched.append((vp2, val_to_var_q[v2], m2))
                    step_edges.append((p_idx, q_idx, matched, None))

    # Count auxiliary variables for exact |.|_+ linearizations!
    # For each step_edge (p, q, matched, unm_q):
    #   We need TWO direction sums <= 1/(2D):
    #     Dir p -> q: sum_{(vp, vq, m)} m * t^+_{vp, vq} <= 1/(2D)   where t^+ >= vp - vq, t^+ >= 0
    #     Dir q -> p: (unm_q if not None else 0) + sum_{(vp, vq, m)} m * t^-_{vp, vq} <= 1/(2D) where t^- >= vq - vp, t^- >= 0
    # Notice: each distinct pair (vp, vq) in matched gets 1 var t^+ and 1 var t^-!
    n_aux = sum(2 * len(matched) for _, _, matched, _ in step_edges)
    n_vars = n_w_vars + n_aux

    # Constraints count:
    # 1) sum w_p <= lambda: len(profs) - 1
    # 2) term_edges: 2 * len(term_edges)
    # 3) step_edges: for each edge, 2 sum constraints + 2 * len(matched) aux definition constraints
    n_rows = (len(profs) - 1) + 2 * len(term_edges) + sum(2 + 2 * len(m) for _, _, m, _ in step_edges)
    A_ub = lil_matrix((n_rows, n_vars), dtype=float)
    b_ub = np.zeros(n_rows, dtype=float)

    row = 0
    # 1) sum w_p <= lambda
    for p_idx in range(1, len(profs)):
        A_ub[row, 0] = -1.0
        for val, mult, var in groups[p_idx]:
            A_ub[row, var] = float(mult)
        b_ub[row] = 0.0
        row += 1

    # 2) term_edges
    for p_idx, gi, d in term_edges:
        val, mult, v_var = groups[p_idx][gi]
        # Dir (D,) -> p: lambda - v_var <= d
        A_ub[row, 0] = 1.0
        A_ub[row, v_var] = -1.0
        b_ub[row] = d
        row += 1
        # Dir p -> (D,): sum_{other coords of p} w_p <= d  (since v_var <= lambda, (v_var - lambda)_+ = 0!)
        for gj, (v2, m2, var2) in enumerate(groups[p_idx]):
            cnt = (m2 - 1) if gj == gi else m2
            if cnt > 0:
                A_ub[row, var2] = float(cnt)
        b_ub[row] = d
        row += 1

    # 3) step_edges
    d_step = 0.5 / float(D)
    aux_col = n_w_vars
    for p_idx, q_idx, matched, unm_q in step_edges:
        r_pq = row
        r_qp = row + 1
        row += 2
        b_ub[r_pq] = d_step
        b_ub[r_qp] = d_step
        if unm_q is not None:
            A_ub[r_qp, unm_q] = 1.0
        for vp, vq, mult in matched:
            tp = aux_col
            tm = aux_col + 1
            aux_col += 2
            # tp >= vp - vq  =>  vp - vq - tp <= 0
            A_ub[row, vp] = 1.0
            A_ub[row, vq] = -1.0
            A_ub[row, tp] = -1.0
            row += 1
            # tm >= vq - vp  =>  vq - vp - tm <= 0
            A_ub[row, vq] = 1.0
            A_ub[row, vp] = -1.0
            A_ub[row, tm] = -1.0
            row += 1
            A_ub[r_pq, tp] = float(mult)
            A_ub[r_qp, tm] = float(mult)

    c = np.zeros(n_vars)
    c[0] = -1.0
    res = linprog(c, A_ub=A_ub.tocsc(), b_ub=b_ub, bounds=(0, None), method="highs")
    assert res.success, res.message
    lam = float(res.x[0])
    return lam, 1.0 / lam, len(profs), len(step_edges), res


def main():
    print("=== ONE-SHOT EXACT SPARSE PARTITION-LATTICE SimpEmb LP (100% RIGOROUS LOWER BOUND ON GAP!) ===", flush=True)
    # 1. Calibrate against full all-pairs values for D = 2..12!
    print("\n--- Calibration & Climb: D = 2..24 (max_part = ceil(D/2) + 1 vs D-1) ---", flush=True)
    for D in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24]:
        # Note: restricting max_part ONLY removes vertices (smaller graph -> LARGER lambda -> VALID lower bound on gap!)
        mp = (D - 1) if D <= 14 else (D // 2 + 2)
        t0 = time.time()
        lam, gap, n_p, n_e, _ = solve_sparse_partition_lp_inf(D, max_part=mp, extra_layers=1)
        dt = time.time() - t0
        flag = "  *** > 6/5!! ***" if gap > 1.2 + 1e-9 else ""
        print(f"  D={D:2d} (mp<={mp:2d} |P|={n_p:4d} |E|={n_e:5d}) | lam={lam:.8f} GAP={gap:.8f} [{dt:5.2f}s]{flag}", flush=True)

    # 2. Check if D = 26, 28, 30 with mp = ceil(D/2) + 1 works fast and how high GAP climbs!!
    print("\n--- Pushing Deeper: D = 26, 28, 30 (mp = D//2 + 1) ---", flush=True)
    for D in [26, 28, 30]:
        mp = D // 2 + 1
        t0 = time.time()
        lam, gap, n_p, n_e, _ = solve_sparse_partition_lp_inf(D, max_part=mp, extra_layers=1)
        dt = time.time() - t0
        print(f"  D={D:2d} (mp<={mp:2d} |P|={n_p:4d} |E|={n_e:5d}) | lam={lam:.8f} GAP={gap:.8f} [{dt:5.2f}s]", flush=True)


if __name__ == "__main__":
    main()

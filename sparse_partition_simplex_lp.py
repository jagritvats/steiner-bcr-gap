"""
ONE-SHOT EXACT SPARSE BIPARTITE PARTITION-LATTICE SimpEmb_inf(D) LP
AND ZERO-FLOAT EXACT-INTEGER LP DUAL CERTIFIER!

MATHEMATICAL GUARANTEE (100% RIGOROUS LOWER BOUND ON liminf_{k->inf} OPT / BCR):
Consider the S_k-symmetric above-simplex point cloud V_{D,k} (partition-profile truncations
of Vicari's SI_{k-1, D} scaled by 1/(2D)) consisting of:
  - Terminals e_1, ..., e_k  (profile (D,)/D),
  - Layer 0: all permutations of integer partitions of D (divided by D) with max part <= max_part, len <= max_len,
  - Layer 1: all permutations of integer partitions of D+1 (divided by D) with max part <= max_part, len <= max_len,
with the exact L1-half metric c(u, v) = 0.5 * ||z(u) - z(v)||_1 on the COMPLETE graph K_{V_{D,k}}.
By the exact potential identity (Theorem 1.1 / Vicari Thm. 3.4):
    OPT_Steiner(K_{V_{D,k}}) = OPT_{BCR+1}(K_{V_{D,k}}) = k - 1   for ALL finite k!

By Bolzano-Weierstrass compactness (Theorem 1.5), the exact optimum lambda*_inf(D) of the
finite-dimensional sparse limit LP SimpEmb_inf(D) (with explicit lambda <= 1 constraint) satisfies:
    limsup_{k -> inf} OPT_BCR(G_{D,k}) / (k - 1) <= lambda*_inf(D),
    liminf_{k -> inf} OPT_Steiner(G_{D,k}) / OPT_BCR(G_{D,k}) >= 1 / lambda*_inf(D).

EXACT-INTEGER LP DUAL CERTIFICATION (`certify_limit_lp_dual_exact`):
Every constraint row of SimpEmb_inf(D) has exact integer coefficients A[r, j] in Z and exact
rational RHS b[r] = b_num[r] / (2*D) with b_num[r] in Z_{>=0}. Given a HiGHS numerical dual
vector y >= 0, we scale to exact integers Y = round(y * scale), repair any tiny negative
reduced-cost deficits using exact nonnegative integer increments on valid bounding rows
(r_pq/r_qp for aux vars, simplex budget rows for w vars, and row 0 lambda <= 1 for col 0),
and independently verify in pure Python exact int arithmetic:
    Y >= 0   AND   (A^T Y)_0 >= scale   AND   (A^T Y)_j >= 0  for all j >= 1.
By elementary weak LP duality (zero floats, zero tolerances):
    lambda*_inf(D) <= (Y^T b_num) / (2 * D * scale),
    1 / lambda*_inf(D) >= (2 * D * scale) / (Y^T b_num)  in Q.
"""
from __future__ import annotations

import argparse
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def floor_dec(q: Fraction, digits: int = 8) -> str:
    """Exact floor-truncated decimal string for a nonnegative Fraction (zero floats)."""
    scale = 10 ** digits
    v = (q.numerator * scale) // q.denominator
    return f"{v // scale}.{v % scale:0{digits}d}"


def ceil_dec(q: Fraction, digits: int = 8) -> str:
    """Exact ceiling-rounded decimal string for a nonnegative Fraction (zero floats)."""
    scale = 10 ** digits
    v = (q.numerator * scale + q.denominator - 1) // q.denominator
    return f"{v // scale}.{v % scale:0{digits}d}"


def gen_partitions(n: int, max_part: int, max_len: int | None = None):
    """All integer partitions of n with every part <= max_part and length <= max_len, as non-increasing tuples."""
    res = []

    def rec(rem: int, mp: int, cur: list[int]):
        if rem == 0:
            res.append(tuple(cur))
            return
        if max_len is not None:
            slots_left = max_len - len(cur)
            if slots_left <= 0 or rem > slots_left * mp:
                return
        for v in range(min(rem, mp), 0, -1):
            rec(rem - v, v, cur + [v])

    rec(n, max_part, [])
    return res


def build_sparse_partition_lp_exact(
    D: int,
    max_part: int | None = None,
    max_len: int | None = None,
    extra_layers: int = 1,
):
    """
    Build the exact integer-coefficient LP representation of SimpEmb_inf(D):
        max  x_0   (= lambda)
        s.t. A x <= b_num / (2 * D),   x >= 0
    including the explicit constraint x_0 <= 1 (row 0, b_num[0] = 2 * D).
    Returns a dict with exact integer matrix rows, b_num, profile/edge counts, and dual-repair metadata.
    """
    if max_part is None:
        max_part = D - 1

    # Build profile list: 0 is terminal (D,), followed by partitions of D, D+1, ...
    profs = [(D,)]
    prof_to_id = {(D,): 0}
    layers = {}
    for s in range(D, D + extra_layers + 1):
        ps = gen_partitions(s, min(max_part, s), max_len=max_len)
        layers[s] = []
        for p in ps:
            if p not in prof_to_id:
                prof_to_id[p] = len(profs)
                profs.append(p)
            layers[s].append(prof_to_id[p])

    # Group distinct values inside each profile p (preserving multiplicity)
    groups = [None]  # idx 0 is terminal (D,) -> var 0 (lambda)
    n_w_vars = 1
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

    # Type 1: Terminal edges (D,) <-> p in Layer D, distance = (D - val) / D = 2*(D - val) / (2*D)
    term_edges = []
    for p_idx in layers[D]:
        g = groups[p_idx]
        for gi, (val, mult, v_var) in enumerate(g):
            term_edges.append((p_idx, gi, 2 * (D - val)))

    # Type 2: Unit-step edges p (sum s) <-> q (sum s+1), distance = 1 / (2*D)
    step_edges = []
    for s in range(D, D + extra_layers):
        for p_idx in layers[s]:
            p = profs[p_idx]
            g_p = groups[p_idx]
            val_to_var_p = {val: var for val, mult, var in g_p}

            # Case A: append a new 1
            q_a = tuple(sorted(p + (1,), reverse=True))
            if q_a in prof_to_id:
                q_idx = prof_to_id[q_a]
                val_to_var_q = {val: var for val, mult, var in groups[q_idx]}
                matched = [(val_to_var_p[val], val_to_var_q[val], mult) for val, mult, _ in g_p]
                unm_q = val_to_var_q[1]
                step_edges.append((p_idx, q_idx, matched, unm_q))

            # Case B: increment one existing distinct value v -> v + 1 (if v + 1 <= max_part)
            for val, mult, vp in g_p:
                if val + 1 > max_part:
                    continue
                lst = list(p)
                lst.remove(val)
                lst.append(val + 1)
                q_b = tuple(sorted(lst, reverse=True))
                if q_b in prof_to_id:
                    q_idx = prof_to_id[q_b]
                    val_to_var_q = {v2: var2 for v2, m2, var2 in groups[q_idx]}
                    matched = [(vp, val_to_var_q[val + 1], 1)]
                    if mult > 1:
                        matched.append((vp, val_to_var_q[val], mult - 1))
                    for v2, m2, vp2 in g_p:
                        if v2 != val:
                            matched.append((vp2, val_to_var_q[v2], m2))
                    step_edges.append((p_idx, q_idx, matched, None))

    n_aux = sum(2 * len(matched) for _, _, matched, _ in step_edges)
    n_vars = n_w_vars + n_aux

    # Exact row-wise sparse integer representation: row_terms[r] = [(col, int_coeff), ...], b_num[r] in Z_{>=0}
    row_terms: list[list[tuple[int, int]]] = []
    b_num: list[int] = []
    w_repair: dict[int, tuple[int, int]] = {}     # w_col -> (budget_row, mult)
    aux_repair: dict[int, tuple[int, int]] = {}   # aux_col -> (step_sum_row, mult)

    # Row 0: explicit lambda <= 1  (i.e. x_0 <= 2*D / (2*D))
    row_terms.append([(0, 1)])
    b_num.append(2 * D)

    # 1) Simplex budget rows: sum m_p(a) w(p, a) - lambda <= 0
    for p_idx in range(1, len(profs)):
        r = len(row_terms)
        terms = [(0, -1)]
        for val, mult, var in groups[p_idx]:
            terms.append((var, mult))
            w_repair[var] = (r, mult)
        row_terms.append(terms)
        b_num.append(0)

    # 2) Type-T terminal edge rows
    for p_idx, gi, d_num in term_edges:
        val, mult, v_var = groups[p_idx][gi]
        # Dir (D,) -> p: lambda - w(p, val) <= (D - val)/D
        row_terms.append([(0, 1), (v_var, -1)])
        b_num.append(d_num)
        # Dir p -> (D,): sum_{other coords} w(p, .) <= (D - val)/D
        terms_back = []
        for gj, (v2, m2, var2) in enumerate(groups[p_idx]):
            cnt = (m2 - 1) if gj == gi else m2
            if cnt > 0:
                terms_back.append((var2, cnt))
        row_terms.append(terms_back)
        b_num.append(d_num)

    # 3) Type-S unit-step rows
    aux_col = n_w_vars
    for p_idx, q_idx, matched, unm_q in step_edges:
        r_pq = len(row_terms)
        r_qp = r_pq + 1
        pq_terms: list[tuple[int, int]] = []
        qp_terms: list[tuple[int, int]] = []
        if unm_q is not None:
            qp_terms.append((unm_q, 1))
        row_terms.append(pq_terms)
        b_num.append(1)
        row_terms.append(qp_terms)
        b_num.append(1)

        for vp, vq, mult in matched:
            tp = aux_col
            tm = aux_col + 1
            aux_col += 2
            pq_terms.append((tp, mult))
            qp_terms.append((tm, mult))
            aux_repair[tp] = (r_pq, mult)
            aux_repair[tm] = (r_qp, mult)
            # vp - vq - tp <= 0
            row_terms.append([(vp, 1), (vq, -1), (tp, -1)])
            b_num.append(0)
            # vq - vp - tm <= 0
            row_terms.append([(vq, 1), (vp, -1), (tm, -1)])
            b_num.append(0)

    assert aux_col == n_vars
    return {
        "D": D,
        "max_part": max_part,
        "max_len": max_len,
        "profs": profs,
        "n_profs": len(profs),
        "n_term_edges": len(term_edges),
        "n_step_edges": len(step_edges),
        "n_w_vars": n_w_vars,
        "n_vars": n_vars,
        "n_rows": len(row_terms),
        "row_terms": row_terms,
        "b_num": b_num,
        "w_repair": w_repair,
        "aux_repair": aux_repair,
    }


def _solve_lp_highs(lp: dict):
    """Build scipy CSC matrix from exact integer representation and solve with HiGHS."""
    n_rows = lp["n_rows"]
    n_vars = lp["n_vars"]
    D = lp["D"]
    rows_idx = []
    cols_idx = []
    vals = []
    for r, terms in enumerate(lp["row_terms"]):
        for col, coeff in terms:
            rows_idx.append(r)
            cols_idx.append(col)
            vals.append(float(coeff))
    A_ub = csc_matrix(
        (np.array(vals, dtype=np.float64), (np.array(rows_idx, dtype=np.int32), np.array(cols_idx, dtype=np.int32))),
        shape=(n_rows, n_vars),
    )
    b_ub = np.array(lp["b_num"], dtype=np.float64) / float(2 * D)
    c = np.zeros(n_vars, dtype=np.float64)
    c[0] = -1.0
    bounds = [(0.0, 1.0)] + [(0.0, None)] * (n_vars - 1)
    method = "highs-ipm" if n_rows > 5000 else "highs"
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method=method)
    assert res.success, res.message
    return res


def solve_sparse_partition_lp_inf(
    D: int,
    max_part: int | None = None,
    max_len: int | None = None,
    extra_layers: int = 1,
):
    """
    One-shot sparse SimpEmb_inf(D) LP at k -> infinity for partitions of D, D+1, ..., D+extra_layers
    with all parts <= max_part and length <= max_len (and explicit lambda <= 1).
    """
    lp = build_sparse_partition_lp_exact(D, max_part=max_part, max_len=max_len, extra_layers=extra_layers)
    res = _solve_lp_highs(lp)
    lam = float(res.x[0])
    return lam, 1.0 / lam, lp["n_profs"], lp["n_step_edges"], res


def certify_limit_lp_dual_exact(
    D: int,
    max_part: int | None = None,
    max_len: int | None = None,
    extra_layers: int = 1,
    scale: int = 10**12,
):
    """
    100% ZERO-FLOAT EXACT-INTEGER LP DUAL CERTIFIER for SimpEmb_inf(D)!

    Produces an exact nonnegative integer dual vector Y in Z_{>=0}^{n_rows} independently verified
    in pure Python int arithmetic to satisfy:
        Y >= 0,   (A^T Y)_0 >= scale,   (A^T Y)_j >= 0   for all j = 1, ..., n_vars - 1.
    By weak LP duality on A x <= b_num / (2*D), x >= 0:
        lambda*_inf(D) <= (Y^T b_num) / (2 * D * scale)  in Q,
        1 / lambda*_inf(D) >= (2 * D * scale) / (Y^T b_num)  in Q.
    """
    t0 = time.time()
    lp = build_sparse_partition_lp_exact(D, max_part=max_part, max_len=max_len, extra_layers=extra_layers)
    res = _solve_lp_highs(lp)
    t_solve = time.time() - t0

    t1 = time.time()
    n_rows = lp["n_rows"]
    n_vars = lp["n_vars"]
    n_w_vars = lp["n_w_vars"]
    row_terms = lp["row_terms"]
    b_num = lp["b_num"]

    # Extract HiGHS inequality duals: for min c^T x s.t. A_ub x <= b_ub, res.ineqlin.marginals <= 0,
    # so y = -marginals >= 0 satisfies A_ub^T y >= -c = e_0!
    y_raw = np.maximum(-np.asarray(res.ineqlin.marginals, dtype=np.float64), 0.0)
    Y = [max(0, int(round(float(v) * scale))) for v in y_raw]

    # Compute exact integer A^T Y
    AtY = [0] * n_vars
    for r, y_r in enumerate(Y):
        if y_r:
            for col, coeff in row_terms[r]:
                AtY[col] += coeff * y_r

    # Step 1: Repair any negative reduced cost on aux variables t^+, t^- via nonnegative step-sum rows
    aux_repair = lp["aux_repair"]
    for j in range(n_w_vars, n_vars):
        if AtY[j] < 0:
            r_step, mult = aux_repair[j]
            delta = (-AtY[j] + mult - 1) // mult
            Y[r_step] += delta
            for col, coeff in row_terms[r_step]:
                AtY[col] += coeff * delta

    # Step 2: Repair any negative reduced cost on w(p, a) variables via profile simplex-budget rows
    w_repair = lp["w_repair"]
    for j in range(1, n_w_vars):
        if AtY[j] < 0:
            r_bud, mult = w_repair[j]
            delta = (-AtY[j] + mult - 1) // mult
            Y[r_bud] += delta
            for col, coeff in row_terms[r_bud]:
                AtY[col] += coeff * delta

    # Step 3: Repair col 0 (lambda) via row 0 (lambda <= 1)
    if AtY[0] < scale:
        delta = scale - AtY[0]
        Y[0] += delta
        AtY[0] += delta

    # INDEPENDENT FROM-SCRATCH PURE-INTEGER DUAL VERIFICATION (ZERO FLOATS!)
    for y_r in Y:
        assert isinstance(y_r, int) and y_r >= 0
    AtY_check = [0] * n_vars
    rhs_num = 0
    for r, y_r in enumerate(Y):
        if y_r:
            rhs_num += y_r * b_num[r]
            for col, coeff in row_terms[r]:
                AtY_check[col] += coeff * y_r

    assert AtY_check[0] >= scale, f"Dual col 0 infeasible: {AtY_check[0]} < {scale}"
    for j in range(1, n_vars):
        assert AtY_check[j] >= 0, f"Dual col {j} infeasible: {AtY_check[j]} < 0"

    lam_ub = Fraction(rhs_num, 2 * D * scale)
    gap_lb = Fraction(2 * D * scale, rhs_num)
    t_cert = time.time() - t1
    t_tot = time.time() - t0

    return {
        "D": D,
        "max_part": lp["max_part"],
        "max_len": lp["max_len"],
        "n_profs": lp["n_profs"],
        "n_step_edges": lp["n_step_edges"],
        "n_rows": n_rows,
        "n_vars": n_vars,
        "scale": scale,
        "primal_lam_flt": float(res.x[0]),
        "lam_ub": lam_ub,
        "gap_lb": gap_lb,
        "t_solve": t_solve,
        "t_cert": t_cert,
        "t_total": t_tot,
    }


def run_exact_limit_certification(max_d: int = 28):
    print("=== ZERO-FLOAT EXACT-Q DUAL CERTIFICATION OF SimpEmb_inf(D) ===", flush=True)
    # 1. Exact small D=2..6 (full caps m_max = D-1, l_max = D+1) matching exact rational optima
    known_exact = {
        2: Fraction(8, 7),
        3: Fraction(36, 31),
        4: Fraction(32, 27),
        5: Fraction(1750, 1469),
        6: Fraction(360, 301),
    }
    print("\n--- Small D = 2..6 (full caps m_max = D-1, l_max = D+1) ---", flush=True)
    for D in [2, 3, 4, 5, 6]:
        if D > max_d:
            continue
        info = certify_limit_lp_dual_exact(D, max_part=D - 1, max_len=D + 1, scale=10**12)
        target = known_exact[D]
        assert info["gap_lb"] <= target and (target - info["gap_lb"]) < Fraction(1, 10**9)
        print(
            f"  [EXACT-Q DUAL PASS] D={D:2d} (mp<={info['max_part']:2d}, l<={info['max_len']:2d}, "
            f"|P|={info['n_profs']:4d}) | lam*<={ceil_dec(info['lam_ub'], 8)} | "
            f"1/lam*>={floor_dec(info['gap_lb'], 8)} (exact={target}) [{info['t_total']:.2f}s]",
            flush=True,
        )

    # 2. Rigorous exact-Q asymptotic dual certificates for D=15 (> 73/60) and D=28 (>= 1.22291122)
    print("\n--- Certified High-D Asymptotic Lower Bounds (Exact-Q Weak Duality) ---", flush=True)
    for D, mp, ml, thresh, label in [
        (15, 14, None, Fraction(73, 60), "> 73/60"),
        (28, 16, 7, Fraction(122291122, 10**8), ">= 1.22291122"),
    ]:
        if D > max_d:
            continue
        info = certify_limit_lp_dual_exact(D, max_part=mp, max_len=ml, scale=10**12)
        if D == 28:
            assert info["n_profs"] == 2551, f"Expected 2551 profiles for D=28, got {info['n_profs']}"
        assert info["gap_lb"] > thresh if label.startswith("> ") else info["gap_lb"] >= thresh, (
            f"Threshold check failed for D={D}: {float(info['gap_lb']):.10f} vs {float(thresh):.10f}"
        )
        ml_str = "None" if ml is None else str(ml)
        print(
            f"  [EXACT-Q DUAL PASS] D={D:2d} (mp<={mp:2d}, l<={ml_str:>4s}, |P|={info['n_profs']:4d}, "
            f"rows={info['n_rows']:,}, vars={info['n_vars']:,}) | "
            f"lam*<={ceil_dec(info['lam_ub'], 8)} | 1/lam*>={floor_dec(info['gap_lb'], 8)} ({label}) "
            f"[solve={info['t_solve']:.2f}s, cert={info['t_cert']:.2f}s, tot={info['t_total']:.2f}s]",
            flush=True,
        )
        print(
            f"    EXACT FRACTION 1/lam* >= {info['gap_lb'].numerator} / {info['gap_lb'].denominator}",
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description="Sparse Partition-Lattice SimpEmb_inf(D) LP & Exact-Q Dual Certifier")
    parser.add_argument(
        "--certify-limit",
        action="store_true",
        help="Run zero-float exact-integer LP dual certification for D=2..6, D=15 (>73/60), and D=28 (>=1.22291122).",
    )
    parser.add_argument(
        "--max-d",
        type=int,
        default=28,
        help="Maximum D to certify with --certify-limit (default: 28; use 15 for fast <1s CI check).",
    )
    args = parser.parse_args()
    if args.certify_limit:
        run_exact_limit_certification(max_d=args.max_d)
        return

    print("=== ONE-SHOT EXACT SPARSE PARTITION-LATTICE SimpEmb_inf(D) LP ===", flush=True)
    print("\n--- Calibration & Climb: D = 2..24 (max_part = ceil(D/2) + 1 vs D-1) ---", flush=True)
    for D in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24]:
        mp = (D - 1) if D <= 14 else (D // 2 + 2)
        t0 = time.time()
        lam, gap, n_p, n_e, _ = solve_sparse_partition_lp_inf(D, max_part=mp, extra_layers=1)
        dt = time.time() - t0
        flag = "  *** > 6/5!! ***" if gap > 1.2 + 1e-9 else ""
        print(f"  D={D:2d} (mp<={mp:2d} |P|={n_p:4d} |E|={n_e:5d}) | lam={lam:.8f} GAP={gap:.8f} [{dt:5.2f}s]{flag}", flush=True)

    print("\n--- Pushing Deeper: D = 26, 28, 30 (mp = D//2 + 1) ---", flush=True)
    for D in [26, 28, 30]:
        mp = D // 2 + 1
        t0 = time.time()
        lam, gap, n_p, n_e, _ = solve_sparse_partition_lp_inf(D, max_part=mp, extra_layers=1)
        dt = time.time() - t0
        print(f"  D={D:2d} (mp<={mp:2d} |P|={n_p:4d} |E|={n_e:5d}) | lam={lam:.8f} GAP={gap:.8f} [{dt:5.2f}s]", flush=True)


if __name__ == "__main__":
    main()

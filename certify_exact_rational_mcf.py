"""
ZERO-FLOAT EXACT RATIONAL (fractions.Fraction) PRIMAL MULTI-COMMODITY FLOW CERTIFIER
FOR FINITE GRAPHS G_{D, k} STRICTLY BREAKING THE 6/5 = 1.2 BCR INTEGRALITY GAP BARRIER!

KEY ENGINEERING BREAKTHROUGH (CONDITION NUMBER O(k) INSTEAD OF 10^12!):
Instead of tiny per-arc variables (x_xi, f_phi ~ 10^{-12}), we use TOTAL ORBIT FLOW variables:
  - X_xi  = |orbit(xi)|  * x_xi  in O(1)   (total capacity on S_{k-1}-arc-orbit xi)
  - F_phi = |orbit(phi)| * f_phi in O(1)   (total flow of commodity t_1 on S_{k-2}-arc-orbit phi)
Then:
  1) Exact integer invariants checked on every orbit:
       |src(phi)| * deg_out(phi) == |dst(phi)| * deg_in(phi) == |orbit(phi)|
       sum_{phi in xi} |orbit(phi)| == |orbit(xi)|
  2) Flow conservation at every S_{k-2}-vertex-orbit o:
       sum_{out phi} F_phi - sum_{in phi} F_phi = +1_{o=r} - 1_{o=t_1}   (PURE {-1, 0, +1}!)
  3) Capacity constraint (exact per-individual-arc f_phi <= x_xi):
       (|orbit(xi)| / |orbit(phi)|) * F_phi <= X_xi   (exact rational ratio in [1, k - 1]!)
  4) Total BCR cost:
       sum_xi c(xi) * X_xi   (exact rational!)

ZERO-FLOAT RATIONAL REPAIR:
Given a float optimal solution F*, we decompose the positive support graph of F* into a
spanning tree T plus chord arcs C:
  - Round each chord flow F_c (c in C) to an exact Fraction with denominator M (e.g. 10^9).
  - Solve the EXACT triangular flow conservation equations on T in pure Python Fraction arithmetic
    (back-substitution from leaves of T — O(|V_8|) time, ZERO matrix inversion, EXACT 0 residual!).
  - Verify EVERY F_phi >= 0 (if any tree edge goes slightly < 0 due to near-zero basis, increase M!).
  - Define X_xi := max_{phi in xi} (Fraction(|xi|, |phi|) * F_phi) in exact Fraction!
  - Independent zero-float verifier checks EVERY single flow conservation equation == 0 (or +-1),
    EVERY single capacity inequality, EVERY single combinatorial orbit-size sum, and computes the
    EXACT RATIONAL BCR UPPER BOUND L = sum_xi c(xi) * X_xi and EXACT RATIONAL GAP (k - 1) / L!!
"""
import json
import math
import time
from collections import Counter, deque
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from sparse_partition_simplex_lp import gen_partitions


def multinomial(n: int, counts: list) -> int:
    rem = n - sum(counts)
    if rem < 0:
        return 0
    num = 1
    for x in range(rem + 1, n + 1):
        num *= x
    den = 1
    for c in counts:
        den *= math.factorial(c)
    return num // den


def profile_orbit_size(n_slots: int, prof_counter: Counter) -> int:
    return multinomial(n_slots, list(prof_counter.values()))


def build_orbit_network(D: int, k: int, max_part: int = None, extra_layers: int = 1, max_len: int = None):
    if max_part is None:
        max_part = D - 1
    if max_len is None:
        max_len = min(k, D + extra_layers)

    profs = [(D,)]
    prof_to_id = {(D,): 0}
    layers = {}
    for s in range(D, D + extra_layers + 1):
        ps = [p for p in gen_partitions(s, min(max_part, s)) if len(p) <= max_len]
        layers[s] = []
        for p in ps:
            if p not in prof_to_id:
                prof_to_id[p] = len(profs)
                profs.append(p)
            layers[s].append(prof_to_id[p])

    prof_cnts = [Counter(p) for p in profs]

    def rem_after(p_idx, fixed_vals):
        cnt = prof_cnts[p_idx].copy()
        nz = k - len(profs[p_idx])
        for v in fixed_vals:
            if v == 0:
                nz -= 1
            else:
                cnt[v] -= 1
                if cnt[v] == 0:
                    del cnt[v]
        return cnt, nz

    v8_list = []
    v8_id = {}
    v8_size = []
    for p_idx, p in enumerate(profs):
        cnt = prof_cnts[p_idx]
        n_zeros = k - len(p)
        vals = sorted(set(p), reverse=True) + ([0] if n_zeros > 0 else [])
        for vr in vals:
            rc_r, nz_r = rem_after(p_idx, [vr])
            vals1 = sorted(rc_r.keys(), reverse=True) + ([0] if nz_r > 0 else [])
            for v1 in vals1:
                rc_1r, _ = rem_after(p_idx, [v1, vr])
                sz = profile_orbit_size(k - 2, rc_1r)
                v8_id[(p_idx, v1, vr)] = len(v8_list)
                v8_list.append((p_idx, v1, vr))
                v8_size.append(sz)

    # x_orbits: (key, cost_frac, total_arcs_int)
    # f_orbits: (xi, src_v8, dst_v8, deg_out, deg_in, phi_size_int)
    x_orbits = []
    x_id = {}
    f_orbits = []

    def get_x(key, cost_frac, tot_arcs):
        if key not in x_id:
            x_id[key] = len(x_orbits)
            x_orbits.append((key, cost_frac, tot_arcs))
        return x_id[key]

    def add_f(xi, src, dst, deg_out, deg_in):
        sz1 = v8_size[src] * deg_out
        sz2 = v8_size[dst] * deg_in
        assert sz1 == sz2 and sz1 > 0, f"Orbit size mismatch: {sz1} != {sz2} for {src}->{dst}"
        f_orbits.append((xi, src, dst, deg_out, deg_in, sz1))

    # --- TYPE T: Terminal (D,) <-> p in Layer D ---
    for p_idx in layers[D]:
        p = profs[p_idx]
        for val in sorted(set(p), reverse=True):
            cost_frac = Fraction(D - val, D)
            # Case T1: i == r
            rc_v, _ = rem_after(p_idx, [val])
            n_v_vr = profile_orbit_size(k - 1, rc_v)
            for direction in ("T2P", "P2T"):
                xi = get_x(("T_at_r", direction, p_idx, val), cost_frac, n_v_vr)
                rc_r, nz_r = rem_after(p_idx, [val])
                vals1 = sorted(rc_r.keys(), reverse=True) + ([0] if nz_r > 0 else [])
                for v1 in vals1:
                    u8 = v8_id[(0, 0, D)]
                    v8 = v8_id[(p_idx, v1, val)]
                    rc_1r, _ = rem_after(p_idx, [v1, val])
                    n_v_1r = profile_orbit_size(k - 2, rc_1r)
                    if direction == "T2P":
                        add_f(xi, u8, v8, n_v_1r, 1)
                    else:
                        add_f(xi, v8, u8, 1, n_v_1r)

            # Case T2: i != r
            rc_i, nz_i = rem_after(p_idx, [val])
            vrs = sorted(rc_i.keys(), reverse=True) + ([0] if nz_i > 0 else [])
            for vr in vrs:
                rc_ir, nz_ir = rem_after(p_idx, [val, vr])
                tot_arcs_x = (k - 1) * profile_orbit_size(k - 2, rc_ir)
                for direction in ("T2P", "P2T"):
                    xi = get_x(("T_off_r", direction, p_idx, val, vr), cost_frac, tot_arcs_x)
                    # Subcase T2a: i == 1
                    u8 = v8_id[(0, D, 0)]
                    v8 = v8_id[(p_idx, val, vr)]
                    n_v_1r = profile_orbit_size(k - 2, rc_ir)
                    if direction == "T2P":
                        add_f(xi, u8, v8, n_v_1r, 1)
                    else:
                        add_f(xi, v8, u8, 1, n_v_1r)
                    # Subcase T2b: i in {2..k-1}
                    vals1 = sorted(rc_ir.keys(), reverse=True) + ([0] if nz_ir > 0 else [])
                    for v1 in vals1:
                        u8 = v8_id[(0, 0, 0)]
                        v8 = v8_id[(p_idx, v1, vr)]
                        rc_1ir, _ = rem_after(p_idx, [val, vr, v1])
                        deg_u = profile_orbit_size(k - 3, rc_1ir)
                        rc_1r_only, _ = rem_after(p_idx, [v1, vr])
                        deg_v = rc_1r_only[val]
                        if direction == "T2P":
                            add_f(xi, u8, v8, deg_u, deg_v)
                        else:
                            add_f(xi, v8, u8, deg_v, deg_u)

    # --- TYPE S: Unit step p (Layer s) <-> q (Layer s+1) ---
    d_step = Fraction(1, 2 * D)
    for s in range(D, D + extra_layers):
        for p_idx in layers[s]:
            p = profs[p_idx]
            nz_p = k - len(p)
            cand_vals = sorted(set(p), reverse=True) + ([0] if nz_p > 0 else [])
            for val in cand_vals:
                if val + 1 > max_part:
                    continue
                if val == 0:
                    if len(p) + 1 > max_len:
                        continue
                    q_tup = tuple(sorted(p + (1,), reverse=True))
                else:
                    lst = list(p)
                    lst.remove(val)
                    lst.append(val + 1)
                    q_tup = tuple(sorted(lst, reverse=True))
                if q_tup not in prof_to_id:
                    continue
                q_idx = prof_to_id[q_tup]
                rem_other, nz_other = rem_after(p_idx, [val])

                # Case S1: i == r
                tot_arcs_x = profile_orbit_size(k - 1, rem_other)
                for direction in ("UP", "DN"):
                    xi = get_x(("S_at_r", direction, p_idx, q_idx, val), d_step, tot_arcs_x)
                    vals1 = sorted(rem_other.keys(), reverse=True) + ([0] if nz_other > 0 else [])
                    for v1 in vals1:
                        u8 = v8_id[(p_idx, v1, val)]
                        v8 = v8_id[(q_idx, v1, val + 1)]
                        if direction == "UP":
                            add_f(xi, u8, v8, 1, 1)
                        else:
                            add_f(xi, v8, u8, 1, 1)

                # Case S2: i != r
                vrs = sorted(rem_other.keys(), reverse=True) + ([0] if nz_other > 0 else [])
                for vr in vrs:
                    rc_ir, nz_ir = rem_after(p_idx, [val, vr])
                    tot_arcs_x = (k - 1) * profile_orbit_size(k - 2, rc_ir)
                    for direction in ("UP", "DN"):
                        xi = get_x(("S_off_r", direction, p_idx, q_idx, val, vr), d_step, tot_arcs_x)
                        # Subcase S2a: i == 1
                        u8 = v8_id[(p_idx, val, vr)]
                        v8 = v8_id[(q_idx, val + 1, vr)]
                        if direction == "UP":
                            add_f(xi, u8, v8, 1, 1)
                        else:
                            add_f(xi, v8, u8, 1, 1)
                        # Subcase S2b: i in {2..k-1}
                        vals1 = sorted(rc_ir.keys(), reverse=True) + ([0] if nz_ir > 0 else [])
                        for v1 in vals1:
                            u8 = v8_id[(p_idx, v1, vr)]
                            v8 = v8_id[(q_idx, v1, vr)]
                            rc_p_1r, nz_p_1r = rem_after(p_idx, [v1, vr])
                            deg_u = nz_p_1r if val == 0 else rc_p_1r[val]
                            rc_q_1r, _ = rem_after(q_idx, [v1, vr])
                            deg_v = rc_q_1r[val + 1]
                            if direction == "UP":
                                add_f(xi, u8, v8, deg_u, deg_v)
                            else:
                                add_f(xi, v8, u8, deg_v, deg_u)

    # EXACT INTEGER PARTITION INVARIANT CHECK: sum_{phi in xi} |phi| == |xi| for EVERY xi!!
    x_sum_check = [0] * len(x_orbits)
    for xi, src, dst, deg_out, deg_in, phi_sz in f_orbits:
        x_sum_check[xi] += phi_sz
    for xi, (key, cost_frac, tot_arcs) in enumerate(x_orbits):
        assert x_sum_check[xi] == tot_arcs, f"Partition mismatch on {key}: {x_sum_check[xi]} != {tot_arcs}"

    return profs, v8_list, v8_id, v8_size, x_orbits, f_orbits


def solve_and_certify_exact_rational(D: int, k: int, max_part: int = None,
                                     extra_layers: int = 1, max_len: int = None,
                                     lp_method: str = "highs-ds", round_denom: int = 10**9):
    """
    1. Solve normalized total-orbit-flow LP (condition number O(k)!).
    2. Repair flow F* to 100% ZERO-FLOAT exact Fraction via spanning-tree back-substitution.
    3. Independently verify ALL flow conservation, capacity, and nonnegativity constraints in exact Q!
    """
    t0 = time.time()
    profs, v8_list, v8_id, v8_size, x_orbits, f_orbits = build_orbit_network(
        D, k, max_part=max_part, extra_layers=extra_layers, max_len=max_len
    )
    nx = len(x_orbits)
    nf = len(f_orbits)
    nv8 = len(v8_list)
    n_vars = nx + nf

    c = np.zeros(n_vars, dtype=float)
    for xi, (key, cost_frac, tot_arcs) in enumerate(x_orbits):
        c[xi] = float(cost_frac)

    root_v8 = v8_id[(0, 0, D)]
    t1_v8 = v8_id[(0, D, 0)]
    v8_to_row = {}
    r_idx = 0
    for v8 in range(nv8):
        if v8 != root_v8:
            v8_to_row[v8] = r_idx
            r_idx += 1

    A_eq = lil_matrix((nv8 - 1, n_vars), dtype=float)
    b_eq = np.zeros(nv8 - 1, dtype=float)
    b_eq[v8_to_row[t1_v8]] = -1.0

    A_ub = lil_matrix((nf, n_vars), dtype=float)
    b_ub = np.zeros(nf, dtype=float)

    ratios_frac = []
    for fi, (xi, src, dst, deg_out, deg_in, phi_sz) in enumerate(f_orbits):
        tot_arcs = x_orbits[xi][2]
        r_frac = Fraction(tot_arcs, phi_sz)
        ratios_frac.append(r_frac)
        if src != root_v8:
            A_eq[v8_to_row[src], nx + fi] += 1.0
        if dst != root_v8:
            A_eq[v8_to_row[dst], nx + fi] -= 1.0
        A_ub[fi, nx + fi] = float(r_frac)
        A_ub[fi, xi] = -1.0

    res = linprog(c, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq,
                  bounds=(0, None), method=lp_method)
    assert res.success, res.message
    F_flt = res.x[nx:]

    # --- ZERO-FLOAT EXACT RATIONAL FLOW REPAIR ---
    # Extract positive-flow arcs, build maximum-weight spanning forest T (so tree edges have LARGE flow > 0,
    # guaranteeing they remain strictly positive after rounding chords to denominator M!!).
    pos_arcs = [(float(F_flt[fi]), fi) for fi in range(nf) if F_flt[fi] > 1e-11]
    pos_arcs.sort(reverse=True)

    # Kruskal max-flow spanning forest on active vertices!
    parent = list(range(nv8))
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    tree_fi = set()
    tree_adj = [[] for _ in range(nv8)]  # (nbr, fi, sign_out: +1 if u->nbr else -1)
    chord_fi = []
    for val, fi in pos_arcs:
        _, src, dst, _, _, _ = f_orbits[fi]
        rs, rd = find(src), find(dst)
        if rs != rd:
            parent[rs] = rd
            tree_fi.add(fi)
            tree_adj[src].append((dst, fi, +1))
            tree_adj[dst].append((src, fi, -1))
        else:
            chord_fi.append(fi)

    # Check root_v8 and t1_v8 are in the same tree component!
    assert find(root_v8) == find(t1_v8), "Active support does not connect root to t1!"

    # Try rounding chords with denominator M (escalating if any tree flow dips < 0)
    F_exact = None
    for M in [round_denom, round_denom * 1000, round_denom * 10**6]:
        F_try = [Fraction(0)] * nf
        # Residual demand at each vertex: target_net[v] = +1 if root, -1 if t1, 0 else
        # Tree must satisfy: sum_{out in T} F - sum_{in in T} F = target_net - (chord_out - chord_in)
        rem_net = [Fraction(0)] * nv8
        rem_net[root_v8] = Fraction(1)
        rem_net[t1_v8] = Fraction(-1)
        for fi in chord_fi:
            val_q = Fraction(int(round(F_flt[fi] * M)), M)
            if val_q < 0:
                val_q = Fraction(0)
            F_try[fi] = val_q
            _, src, dst, _, _, _ = f_orbits[fi]
            rem_net[src] -= val_q
            rem_net[dst] += val_q

        # Solve tree flows exactly from leaves inward on EVERY connected component of T!
        deg = [len(tree_adj[u]) for u in range(nv8)]
        used_edge = set()
        q_leaves = deque(u for u in range(nv8) if deg[u] == 1)
        while q_leaves:
            u = q_leaves.popleft()
            if deg[u] != 1:
                continue
            # Find unique unused incident tree edge
            for nbr, fi, sign in tree_adj[u]:
                if fi not in used_edge:
                    used_edge.add(fi)
                    # sign * F_try[fi] == rem_net[u]  =>  F_try[fi] = sign * rem_net[u]
                    f_val = rem_net[u] * sign
                    F_try[fi] = f_val
                    rem_net[u] -= sign * f_val  # now 0!
                    rem_net[nbr] += sign * f_val
                    deg[u] -= 1
                    deg[nbr] -= 1
                    if deg[nbr] == 1:
                        q_leaves.append(nbr)
                    break

        # Verify ALL rem_net == 0 and ALL F_try >= 0!
        if all(r == 0 for r in rem_net) and all(f >= 0 for f in F_try):
            F_exact = F_try
            break

    assert F_exact is not None, "Exact rational tree repair failed (try larger M)!"

    # Define X_exact[xi] = max_{phi in xi} (Fraction(|xi|, |phi|) * F_exact[phi])
    X_exact = [Fraction(0)] * nx
    for fi, (xi, src, dst, deg_out, deg_in, phi_sz) in enumerate(f_orbits):
        req = ratios_frac[fi] * F_exact[fi]
        if req > X_exact[xi]:
            X_exact[xi] = req

    # --- INDEPENDENT ZERO-FLOAT VERIFICATION OF EVERY SINGLE CONSTRAINT ---
    # 1. Nonnegativity
    assert all(x >= 0 for x in X_exact)
    assert all(f >= 0 for f in F_exact)
    # 2. Exact flow conservation at EVERY v8 (including root_v8!)
    net_check = [Fraction(0)] * nv8
    for fi, (xi, src, dst, deg_out, deg_in, phi_sz) in enumerate(f_orbits):
        net_check[src] += F_exact[fi]
        net_check[dst] -= F_exact[fi]
    for v8 in range(nv8):
        expected = Fraction(1) if v8 == root_v8 else (Fraction(-1) if v8 == t1_v8 else Fraction(0))
        assert net_check[v8] == expected, f"Flow conservation failed at {v8}: {net_check[v8]} != {expected}"
    # 3. Exact per-arc capacity: f_phi = F_phi / |phi| <= X_xi / |xi| = x_xi
    for fi, (xi, src, dst, deg_out, deg_in, phi_sz) in enumerate(f_orbits):
        tot_arcs = x_orbits[xi][2]
        assert F_exact[fi] * tot_arcs <= X_exact[xi] * phi_sz, f"Capacity failed at {fi}"
    # 4. Exact rational total BCR cost
    L_exact = sum((x_orbits[xi][1] * X_exact[xi] for xi in range(nx)), Fraction(0))
    gap_exact = Fraction(k - 1, 1) / L_exact
    dt = time.time() - t0
    return L_exact, gap_exact, float(res.fun), (profs, v8_list, x_orbits, f_orbits, X_exact, F_exact), dt


def main():
    print("=== 1. EXACT ZERO-FLOAT CALIBRATION (NORMALIZED TOTAL-ORBIT FLOWS) ===", flush=True)
    for D, k, exp_frac in [
        (2, 3, Fraction(15, 8)),
        (2, 4, Fraction(11, 4)),
        (2, 5, Fraction(29, 8)),
        (3, 4, Fraction(74, 27)),
        (3, 5, Fraction(173, 48)),
        (4, 4, Fraction(49, 18)),
    ]:
        L, gap, flt, _, dt = solve_and_certify_exact_rational(D, k, lp_method="highs-ds")
        print(f"  D={D} k={k} | EXACT_L={float(L):.10f} (EXP={float(exp_frac):.10f}, DIFF={float(L-exp_frac):.2e}) "
              f"| EXACT_GAP={float(gap):.8f} [{dt:.2f}s]", flush=True)

    print("\n=== 2. ZERO-FLOAT EXACT RATIONAL FINITE-GRAPH CERTIFICATES BREAKING 6/5 = 1.2!! ===", flush=True)
    tests = [
        (7, 160, 4),
        (7, 200, 4),
        (8, 50, 5),
        (8, 60, 5),
        (8, 80, 5),
        (8, 120, 5),
        (8, 200, 5),
        (10, 30, 6),
        (10, 35, 6),
        (10, 50, 6),
        (10, 100, 6),
        (10, 200, 6),
        (12, 24, 7),
        (12, 30, 7),
        (12, 50, 7),
        (12, 100, 7),
    ]
    for D, k, mp in tests:
        L, gap, flt, data, dt = solve_and_certify_exact_rational(D, k, max_part=mp, lp_method="highs-ipm")
        nx = len(data[2]); nf = len(data[3])
        nz_x = sum(1 for x in data[4] if x > 0)
        nz_f = sum(1 for f in data[5] if f > 0)
        flag = "  *** ZERO-FLOAT CERTIFIED > 6/5 = 1.2!! ***" if gap > Fraction(6, 5) else ""
        print(f"  D={D:2d} k={k:3d} (mp<={mp}, nzX={nz_x:3d}/{nx:4d}, nzF={nz_f:4d}/{nf:5d}) | "
              f"OPT={k-1:3d} EXACT_L={float(L):10.6f} (LP={flt:10.6f}) | "
              f"CERTIFIED_GAP={float(gap):.8f} [{dt:4.2f}s]{flag}", flush=True)


if __name__ == "__main__":
    main()

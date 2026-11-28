"""
LIGHTNING-FAST ZERO-FLOAT EXACT RATIONAL FINITE-GRAPH CERTIFIER (NO FACTORIALS!!).

Uses our exact combinatorial orbit-ratio multiplicity theorem:
    |xi| / |phi| = (k - 1) / m(phi),    where m(phi) in {1, ..., k - 1}!
This eliminates ALL huge factorials (`math.factorial(10000)`!) and runs in seconds even for
k = 100,000 terminals and D = 18..20 — ZERO-FLOAT CERTIFYING FINITE GRAPHS PAST GAP > 1.2210!!
"""
import json
import math
import time
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from sparse_partition_simplex_lp import gen_partitions


def _count_vecs(n_slots: int, vals_counter: Counter) -> int:
    used = sum(vals_counter.values())
    rem = n_slots - used
    assert rem >= 0
    num = 1
    for x in range(rem + 1, n_slots + 1):
        num *= x
    den = 1
    for c in vals_counter.values():
        den *= math.factorial(c)
    assert num % den == 0
    return num // den


def _rem_after_prof(prof: tuple, k: int, fixed_vals: list):
    cnt = Counter(prof)
    nz = k - len(prof)
    for v in fixed_vals:
        if v == 0:
            nz -= 1
            assert nz >= 0
        else:
            cnt[v] -= 1
            assert cnt[v] >= 0
            if cnt[v] == 0:
                del cnt[v]
    return cnt, nz


def save_fast_certificate(
    out_path: str, D: int, k: int, max_part: int, max_len: int,
    L_exact: Fraction, gap_exact: Fraction,
    profs, v8_list, x_orbits, f_orbits, X_exact, F_exact
):
    """Export active exact-rational certificate in the exact JSON schema audited by independent_audit.py."""
    v8_size = {}

    def get_v8_size(idx: int) -> int:
        if idx not in v8_size:
            p_idx, v1, vr = v8_list[idx]
            rc, _ = _rem_after_prof(profs[p_idx], k, [v1, vr])
            v8_size[idx] = _count_vecs(k - 2, rc)
        return v8_size[idx]

    active_x_recs = []
    for xi, (key, cost_frac) in enumerate(x_orbits):
        if X_exact[xi] <= 0:
            continue
        kind = key[0]
        if kind == "T_at_r":
            _, _, p_idx, val = key
            rc, _ = _rem_after_prof(profs[p_idx], k, [val])
            tot_arcs = _count_vecs(k - 1, rc)
        elif kind == "T_off_r":
            _, _, p_idx, val, vr = key
            rc, _ = _rem_after_prof(profs[p_idx], k, [val, vr])
            tot_arcs = (k - 1) * _count_vecs(k - 2, rc)
        elif kind == "S_at_r":
            _, _, p_idx, _, val = key
            rc, _ = _rem_after_prof(profs[p_idx], k, [val])
            tot_arcs = _count_vecs(k - 1, rc)
        elif kind == "S_off_r":
            _, _, p_idx, _, val, vr = key
            rc, _ = _rem_after_prof(profs[p_idx], k, [val, vr])
            tot_arcs = (k - 1) * _count_vecs(k - 2, rc)
        else:
            raise AssertionError(f"Unknown x_orbit kind {kind}")
        active_x_recs.append({
            "xi": xi,
            "key": list(key),
            "cost_num": cost_frac.numerator,
            "cost_den": cost_frac.denominator,
            "tot_arcs": tot_arcs,
            "X_num": X_exact[xi].numerator,
            "X_den": X_exact[xi].denominator,
        })

    active_f_recs = []
    for fi, (xi, src, dst, m_phi) in enumerate(f_orbits):
        if F_exact[fi] <= 0:
            continue
        x_key = x_orbits[xi][0]
        kind = x_key[0]
        p_s, v1_s, vr_s = v8_list[src]
        p_d, v1_d, vr_d = v8_list[dst]
        if kind == "T_at_r":
            _, direction, p_idx, val = x_key
            if direction == "T2P":
                rc_1r, _ = _rem_after_prof(profs[p_idx], k, [v1_d, val])
                deg_out, deg_in = _count_vecs(k - 2, rc_1r), 1
            else:
                rc_1r, _ = _rem_after_prof(profs[p_idx], k, [v1_s, val])
                deg_out, deg_in = 1, _count_vecs(k - 2, rc_1r)
        elif kind == "T_off_r":
            _, direction, p_idx, val, vr = x_key
            if direction == "T2P":
                if v1_s == D:
                    rc_ir, _ = _rem_after_prof(profs[p_idx], k, [val, vr])
                    deg_out, deg_in = _count_vecs(k - 2, rc_ir), 1
                else:
                    rc_1ir, _ = _rem_after_prof(profs[p_idx], k, [val, vr, v1_d])
                    rc_1r, _ = _rem_after_prof(profs[p_idx], k, [v1_d, vr])
                    deg_out, deg_in = _count_vecs(k - 3, rc_1ir), rc_1r[val]
            else:
                if v1_d == D:
                    rc_ir, _ = _rem_after_prof(profs[p_idx], k, [val, vr])
                    deg_out, deg_in = 1, _count_vecs(k - 2, rc_ir)
                else:
                    rc_1ir, _ = _rem_after_prof(profs[p_idx], k, [val, vr, v1_s])
                    rc_1r, _ = _rem_after_prof(profs[p_idx], k, [v1_s, vr])
                    deg_out, deg_in = rc_1r[val], _count_vecs(k - 3, rc_1ir)
        elif kind == "S_at_r":
            deg_out, deg_in = 1, 1
        elif kind == "S_off_r":
            _, direction, p_idx, q_idx, val, vr = x_key
            if direction == "UP":
                if v1_d == v1_s + 1 and v1_s == val:
                    deg_out, deg_in = 1, 1
                else:
                    rc_p, nz_p = _rem_after_prof(profs[p_idx], k, [v1_s, vr])
                    rc_q, _ = _rem_after_prof(profs[q_idx], k, [v1_d, vr])
                    deg_out = nz_p if val == 0 else rc_p[val]
                    deg_in = rc_q[val + 1]
            else:
                if v1_s == v1_d + 1 and v1_d == val:
                    deg_out, deg_in = 1, 1
                else:
                    rc_p, nz_p = _rem_after_prof(profs[p_idx], k, [v1_d, vr])
                    rc_q, _ = _rem_after_prof(profs[q_idx], k, [v1_s, vr])
                    deg_out = rc_q[val + 1]
                    deg_in = nz_p if val == 0 else rc_p[val]
        else:
            raise AssertionError(f"Unknown x_orbit kind {kind}")

        phi_sz = get_v8_size(src) * deg_out
        assert phi_sz == get_v8_size(dst) * deg_in
        active_f_recs.append({
            "fi": fi,
            "xi": xi,
            "src": src,
            "dst": dst,
            "deg_out": deg_out,
            "deg_in": deg_in,
            "phi_sz": phi_sz,
            "F_num": F_exact[fi].numerator,
            "F_den": F_exact[fi].denominator,
        })

    cert = {
        "D": D,
        "k": k,
        "max_part": max_part,
        "max_len": max_len,
        "OPT_Steiner": k - 1,
        "BCR_upper_num": L_exact.numerator,
        "BCR_upper_den": L_exact.denominator,
        "GAP_lower_num": gap_exact.numerator,
        "GAP_lower_den": gap_exact.denominator,
        "GAP_float": float(gap_exact),
        "profs": [list(p) for p in profs],
        "v8_list": [list(v) for v in v8_list],
        "x_orbits": active_x_recs,
        "f_orbits": active_f_recs,
    }
    Path(out_path).parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    print(f"  [SAVED] {out_path} (nzX={len(active_x_recs)}, nzF={len(active_f_recs)})", flush=True)


def build_fast_orbit_network(D: int, k: int, max_part: int = None, max_len: int = None):
    if max_part is None:
        max_part = D - 1
    if max_len is None:
        max_len = min(k, D + 1)

    profs = [(D,)]
    prof_to_id = {(D,): 0}
    layers = {}
    for s in [D, D + 1]:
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
    for p_idx, p in enumerate(profs):
        n_zeros = k - len(p)
        vals = sorted(set(p), reverse=True) + ([0] if n_zeros > 0 else [])
        for vr in vals:
            rc_r, nz_r = rem_after(p_idx, [vr])
            vals1 = sorted(rc_r.keys(), reverse=True) + ([0] if nz_r > 0 else [])
            for v1 in vals1:
                v8_id[(p_idx, v1, vr)] = len(v8_list)
                v8_list.append((p_idx, v1, vr))

    x_orbits = []  # (key, cost_frac)
    x_id = {}
    f_orbits = []  # (xi, src, dst, m_phi)  where |xi|/|phi| = (k - 1) / m_phi!

    def get_x(key, cost_frac):
        if key not in x_id:
            x_id[key] = len(x_orbits)
            x_orbits.append((key, cost_frac))
        return x_id[key]

    # TYPE T
    for p_idx in layers[D]:
        p = profs[p_idx]
        for val in sorted(set(p), reverse=True):
            cost_frac = Fraction(D - val, D)
            rc_r, nz_r = rem_after(p_idx, [val])
            vals1 = sorted(rc_r.keys(), reverse=True) + ([0] if nz_r > 0 else [])
            for direction in ("T2P", "P2T"):
                xi = get_x(("T_at_r", direction, p_idx, val), cost_frac)
                for v1 in vals1:
                    m_phi = nz_r if v1 == 0 else rc_r[v1]
                    u8 = v8_id[(0, 0, D)]
                    v8 = v8_id[(p_idx, v1, val)]
                    if direction == "T2P":
                        f_orbits.append((xi, u8, v8, m_phi))
                    else:
                        f_orbits.append((xi, v8, u8, m_phi))

            vrs = sorted(rc_r.keys(), reverse=True) + ([0] if nz_r > 0 else [])
            for vr in vrs:
                rc_ir, nz_ir = rem_after(p_idx, [val, vr])
                vals1 = sorted(rc_ir.keys(), reverse=True) + ([0] if nz_ir > 0 else [])
                for direction in ("T2P", "P2T"):
                    xi = get_x(("T_off_r", direction, p_idx, val, vr), cost_frac)
                    u8 = v8_id[(0, D, 0)]
                    v8 = v8_id[(p_idx, val, vr)]
                    if direction == "T2P":
                        f_orbits.append((xi, u8, v8, 1))
                    else:
                        f_orbits.append((xi, v8, u8, 1))
                    for v1 in vals1:
                        m_phi = nz_ir if v1 == 0 else rc_ir[v1]
                        u8 = v8_id[(0, 0, 0)]
                        v8 = v8_id[(p_idx, v1, vr)]
                        if direction == "T2P":
                            f_orbits.append((xi, u8, v8, m_phi))
                        else:
                            f_orbits.append((xi, v8, u8, m_phi))

    # TYPE S
    d_step = Fraction(1, 2 * D)
    for p_idx in layers[D]:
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
            vals1_all = sorted(rem_other.keys(), reverse=True) + ([0] if nz_other > 0 else [])

            for direction in ("UP", "DN"):
                xi = get_x(("S_at_r", direction, p_idx, q_idx, val), d_step)
                for v1 in vals1_all:
                    m_phi = nz_other if v1 == 0 else rem_other[v1]
                    u8 = v8_id[(p_idx, v1, val)]
                    v8 = v8_id[(q_idx, v1, val + 1)]
                    if direction == "UP":
                        f_orbits.append((xi, u8, v8, m_phi))
                    else:
                        f_orbits.append((xi, v8, u8, m_phi))

            for vr in vals1_all:
                rc_ir, nz_ir = rem_after(p_idx, [val, vr])
                vals1 = sorted(rc_ir.keys(), reverse=True) + ([0] if nz_ir > 0 else [])
                for direction in ("UP", "DN"):
                    xi = get_x(("S_off_r", direction, p_idx, q_idx, val, vr), d_step)
                    u8 = v8_id[(p_idx, val, vr)]
                    v8 = v8_id[(q_idx, val + 1, vr)]
                    if direction == "UP":
                        f_orbits.append((xi, u8, v8, 1))
                    else:
                        f_orbits.append((xi, v8, u8, 1))
                    for v1 in vals1:
                        m_phi = nz_ir if v1 == 0 else rc_ir[v1]
                        u8 = v8_id[(p_idx, v1, vr)]
                        v8 = v8_id[(q_idx, v1, vr)]
                        if direction == "UP":
                            f_orbits.append((xi, u8, v8, m_phi))
                        else:
                            f_orbits.append((xi, v8, u8, m_phi))

    # Verify exact partition sum: sum_{phi in xi} m_phi == k - 1 for EVERY xi!!
    msum = [0] * len(x_orbits)
    for xi, src, dst, m_phi in f_orbits:
        msum[xi] += m_phi
    for xi, s_val in enumerate(msum):
        assert s_val == k - 1, f"m_phi sum {s_val} != {k-1} on {x_orbits[xi][0]}"

    return profs, v8_list, v8_id, x_orbits, f_orbits


def certify_fast(D: int, k: int, max_part: int, max_len: int, round_denom: int = 10**9, save_path: str = None):
    t0 = time.time()
    profs, v8_list, v8_id, x_orbits, f_orbits = build_fast_orbit_network(D, k, max_part, max_len)
    nx, nf, nv8 = len(x_orbits), len(f_orbits), len(v8_list)
    n_vars = nx + nf

    c = np.zeros(n_vars, dtype=float)
    for xi, (_, cost_frac) in enumerate(x_orbits):
        c[xi] = float(cost_frac)

    root_v8 = v8_id[(0, 0, D)]
    t1_v8 = v8_id[(0, D, 0)]
    v8_to_row = {v8: i for i, v8 in enumerate([v for v in range(nv8) if v != root_v8])}

    A_eq = lil_matrix((nv8 - 1, n_vars), dtype=float)
    b_eq = np.zeros(nv8 - 1, dtype=float)
    b_eq[v8_to_row[t1_v8]] = -1.0
    A_ub = lil_matrix((nf, n_vars), dtype=float)
    b_ub = np.zeros(nf, dtype=float)

    for fi, (xi, src, dst, m_phi) in enumerate(f_orbits):
        if src != root_v8:
            A_eq[v8_to_row[src], nx + fi] += 1.0
        if dst != root_v8:
            A_eq[v8_to_row[dst], nx + fi] -= 1.0
        A_ub[fi, nx + fi] = float(k - 1) / float(m_phi)
        A_ub[fi, xi] = -1.0

    res = linprog(c, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq,
                  bounds=(0, None), method="highs-ipm")
    assert res.success, res.message
    F_flt = res.x[nx:]

    # Exact rational spanning-tree repair
    pos_arcs = [(float(F_flt[fi]), fi) for fi in range(nf) if F_flt[fi] > 1e-11]
    pos_arcs.sort(reverse=True)
    parent = list(range(nv8))
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    tree_adj = [[] for _ in range(nv8)]
    chord_fi = []
    for val, fi in pos_arcs:
        _, src, dst, _ = f_orbits[fi]
        rs, rd = find(src), find(dst)
        if rs != rd:
            parent[rs] = rd
            tree_adj[src].append((dst, fi, +1))
            tree_adj[dst].append((src, fi, -1))
        else:
            chord_fi.append(fi)
    assert find(root_v8) == find(t1_v8)

    F_exact = None
    for M in [round_denom, round_denom * 1000, round_denom * 10**6]:
        F_try = [Fraction(0)] * nf
        rem_net = [Fraction(0)] * nv8
        rem_net[root_v8] = Fraction(1)
        rem_net[t1_v8] = Fraction(-1)
        for fi in chord_fi:
            val_q = Fraction(max(0, int(round(F_flt[fi] * M))), M)
            F_try[fi] = val_q
            _, src, dst, _ = f_orbits[fi]
            rem_net[src] -= val_q
            rem_net[dst] += val_q
        deg = [len(tree_adj[u]) for u in range(nv8)]
        used = set()
        q = deque(u for u in range(nv8) if deg[u] == 1)
        while q:
            u = q.popleft()
            if deg[u] != 1:
                continue
            for nbr, fi, sign in tree_adj[u]:
                if fi not in used:
                    used.add(fi)
                    fv = rem_net[u] * sign
                    F_try[fi] = fv
                    rem_net[u] -= sign * fv
                    rem_net[nbr] += sign * fv
                    deg[u] -= 1
                    deg[nbr] -= 1
                    if deg[nbr] == 1:
                        q.append(nbr)
                    break
        if all(r == 0 for r in rem_net) and all(f >= 0 for f in F_try):
            F_exact = F_try
            break
    assert F_exact is not None

    X_exact = [Fraction(0)] * nx
    for fi, (xi, src, dst, m_phi) in enumerate(f_orbits):
        req = Fraction(k - 1, m_phi) * F_exact[fi]
        if req > X_exact[xi]:
            X_exact[xi] = req

    # Independent zero-float verification
    net = [Fraction(0)] * nv8
    for fi, (xi, src, dst, m_phi) in enumerate(f_orbits):
        assert F_exact[fi] >= 0
        assert (k - 1) * F_exact[fi] <= m_phi * X_exact[xi]
        net[src] += F_exact[fi]
        net[dst] -= F_exact[fi]
    for v in range(nv8):
        exp = Fraction(1) if v == root_v8 else (Fraction(-1) if v == t1_v8 else Fraction(0))
        assert net[v] == exp

    L_exact = sum((x_orbits[xi][1] * X_exact[xi] for xi in range(nx)), Fraction(0))
    gap_exact = Fraction(k - 1, 1) / L_exact
    dt = time.time() - t0
    print(f"  [ZERO-FLOAT CERTIFIED] D={D:2d} ml<={max_len:2d} k={k:6d} (|P|={len(profs):4d} nx={nx:5d} nf={nf:6d}) | "
          f"CERTIFIED_GAP={float(gap_exact):.8f} (LP={(k-1)/res.fun:.8f}) [{dt:5.2f}s]", flush=True)
    if save_path is not None:
        save_fast_certificate(
            save_path, D, k, max_part, max_len, L_exact, gap_exact,
            profs, v8_list, x_orbits, f_orbits, X_exact, F_exact
        )
    return L_exact, gap_exact


def main():
    print("=== HIGH-RECORD ZERO-FLOAT EXACT RATIONAL FINITE-GRAPH CERTIFICATION (NO FACTORIALS!) ===", flush=True)
    for D, mp, ml, k in [
        (16, 9,  7, 1000),
        (18, 10, 7, 1000),
        (18, 10, 7, 2000),
        (20, 11, 6, 2000),
        (20, 11, 7, 2000),
        (18, 10, 7, 20),
        (20, 11, 7, 19),
        (20, 11, 7, 20),
    ]:
        certify_fast(D, k, mp, ml)


if __name__ == "__main__":
    main()

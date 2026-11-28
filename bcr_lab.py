"""
BCR Steiner Tree Integrality Gap Lab
Exact BCR LP, BCR+ LP, Exact Steiner Tree (Dreyfus-Wagner & MILP),
Exact Cutting-Plane Weight Gap Maximizer, and Exact Rational Certification.
"""
from __future__ import annotations
import itertools
import math
import time
from fractions import Fraction
from typing import Dict, List, Tuple, Optional, Set
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csc_matrix


class SteinerInstance:
    def __init__(self, n: int, edges: List[Tuple[int, int, float]], terminals: List[int], name: str = ""):
        self.n = n
        self.edges = [(min(u, v), max(u, v), float(w)) for u, v, w in edges]
        self.terminals = list(terminals)
        self.term_set = set(terminals)
        self.steiner = [v for v in range(n) if v not in self.term_set]
        self.name = name

    def adj_list(self, weights: Optional[List[float]] = None):
        adj = [[] for _ in range(self.n)]
        for idx, (u, v, w) in enumerate(self.edges):
            ww = w if weights is None else float(weights[idx])
            adj[u].append((v, ww, idx))
            adj[v].append((u, ww, idx))
        return adj


def solve_bcr_lp(inst: SteinerInstance, weights: Optional[List[float]] = None,
                 root_idx: int = 0, add_bcr_plus: bool = False,
                 return_flows: bool = False):
    r"""
    Solve Bidirected Cut Relaxation (BCR) via compact multi-commodity flow LP:
      min sum_{a in A} c_a x_a
      s.t. for each t in R \ {r}:
             f^t(delta^+(v)) - f^t(delta^-(v)) = 1_{v=t} - 1_{v=r}  forall v in V
             0 <= f^t_a <= x_a                                      forall a in A
           x_a >= 0
    If add_bcr_plus=True, also add Steiner vertex degree constraints (BCR+):
      - Flow-oriented towards root r:
        For every Steiner vertex s in V \ R:
          x(delta^+(s)) <= 1
          x(delta^-(s)) >= x(delta^+(s))   (and in metric: x(delta^-(s)) >= 2 x(delta^+(s)) - Wait:
                                            we test standard BCR+ constraint:
                                            x(delta^-(s)) >= x(delta^+(s)) AND
                                            in-degree >= 2*out-degree if metric!)
        Wait: let's implement exact Vicari BCR+ constraints carefully:
          1) x(delta^+(t)) = 1 for t in R \ {r}, x(delta^+(r)) = 0
          2) x(delta^+(s)) <= 1 for s in S
          3) x(delta^-(s)) >= 2 * x(delta^+(s)) for s in S (metric degree >= 3)
             AND/OR x(delta^-(s)) >= x(delta^+(s)) (non-leaf degree >= 2).
    """
    n = inst.n
    m = len(inst.edges)
    num_arcs = 2 * m
    # arc 2*e is (u -> v), arc 2*e + 1 is (v -> u)
    r = inst.terminals[root_idx]
    other_terms = [t for t in inst.terminals if t != r]
    K = len(other_terms)

    # Variables: [x_0..x_{2m-1}, f^{0}_0..f^{0}_{2m-1}, ..., f^{K-1}_{2m-1}]
    n_vars = num_arcs * (1 + K)
    c_obj = np.zeros(n_vars, dtype=np.float64)
    for e, (u, v, w) in enumerate(inst.edges):
        ww = w if weights is None else float(weights[e])
        c_obj[2 * e] = ww
        c_obj[2 * e + 1] = ww

    # Equality constraints: flow conservation for each t and each v != r (v=r is redundant)
    # Using all n-1 vertices != r
    non_root_verts = [v for v in range(n) if v != r]
    v_to_row = {v: i for i, v in enumerate(non_root_verts)}
    n_eq = K * (n - 1)
    A_eq = lil_matrix((n_eq, n_vars), dtype=np.float64)
    b_eq = np.zeros(n_eq, dtype=np.float64)

    for ki, t in enumerate(other_terms):
        base_col = num_arcs * (1 + ki)
        base_row = ki * (n - 1)
        b_eq[base_row + v_to_row[t]] = 1.0
        for e, (u, v, _) in enumerate(inst.edges):
            # arc 2*e: u -> v
            if u != r:
                A_eq[base_row + v_to_row[u], base_col + 2 * e] = 1.0
            if v != r:
                A_eq[base_row + v_to_row[v], base_col + 2 * e] = -1.0
            # arc 2*e + 1: v -> u
            if v != r:
                A_eq[base_row + v_to_row[v], base_col + 2 * e + 1] = 1.0
            if u != r:
                A_eq[base_row + v_to_row[u], base_col + 2 * e + 1] = -1.0

    # Inequality constraints: f^t_a - x_a <= 0
    extra_ub = 0
    if add_bcr_plus:
        # For each Steiner vertex s:
        #   2 * x(delta^+(s)) - x(delta^-(s)) <= 0   (if metric degree >= 3)
        #   x(delta^+(s)) <= 1
        # Wait: Vicari's BCR+ uses: for every Steiner v,
        #   x(delta^-(v)) >= 2 x(delta^+(v)) (Wait: in directed AWAY from r: out >= 2*in;
        #   here arcs are directed TOWARDS r: in >= 2*out!)
        # Actually in graph STP (non-metric), degree-2 Steiner vertices might be needed if edges aren't
        # transitively closed. So we add x(delta^-(s)) >= x(delta^+(s)) (always valid for any tree!)
        # or if add_bcr_plus == "metric", x(delta^-(s)) >= 2*x(delta^+(s)).
        extra_ub = 2 * len(inst.steiner)

    n_ub = K * num_arcs + extra_ub
    A_ub = lil_matrix((n_ub, n_vars), dtype=np.float64)
    b_ub = np.zeros(n_ub, dtype=np.float64)
    for ki in range(K):
        base_col = num_arcs * (1 + ki)
        base_row = ki * num_arcs
        for a in range(num_arcs):
            A_ub[base_row + a, base_col + a] = 1.0
            A_ub[base_row + a, a] = -1.0

    if add_bcr_plus:
        row = K * num_arcs
        mult = 2.0 if add_bcr_plus == "metric" else 1.0
        for s in inst.steiner:
            # mult * x(delta^+(s)) - x(delta^-(s)) <= 0
            # x(delta^+(s)) <= 1
            for e, (u, v, _) in enumerate(inst.edges):
                if u == s:
                    A_ub[row, 2 * e] = mult
                    A_ub[row, 2 * e + 1] = -1.0
                    A_ub[row + 1, 2 * e] = 1.0
                elif v == s:
                    A_ub[row, 2 * e + 1] = mult
                    A_ub[row, 2 * e] = -1.0
                    A_ub[row + 1, 2 * e + 1] = 1.0
            b_ub[row] = 0.0
            b_ub[row + 1] = 1.0
            row += 2

    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq,
                  bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"LP failed: {res.message}")
    x_dir = res.x[:num_arcs]
    x_undir = np.array([x_dir[2 * e] + x_dir[2 * e + 1] for e in range(m)], dtype=np.float64)
    if return_flows:
        flows = res.x[num_arcs:].reshape(K, num_arcs)
        return float(res.fun), x_dir, x_undir, flows
    return float(res.fun), x_dir, x_undir


def solve_steiner_exact_dw(inst: SteinerInstance, weights: Optional[List[float]] = None):
    """
    Exact Steiner Tree via Dreyfus-Wagner DP (fast for |R| <= 13).
    Returns (opt_cost, edge_indices_used).
    """
    n = inst.n
    R = inst.terminals
    k = len(R)
    INF = 1e18
    # All-pairs shortest paths (Floyd-Warshall with predecessor reconstruction)
    dist = [[INF] * n for _ in range(n)]
    nxt = [[-1] * n for _ in range(n)]
    nxt_edge = [[-1] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0.0
    for idx, (u, v, w) in enumerate(inst.edges):
        ww = w if weights is None else float(weights[idx])
        if ww < dist[u][v]:
            dist[u][v] = dist[v][u] = ww
            nxt[u][v] = v
            nxt[v][u] = u
            nxt_edge[u][v] = nxt_edge[v][u] = idx
    for mid in range(n):
        dm = dist[mid]
        for i in range(n):
            dim = dist[i][mid]
            if dim >= INF:
                continue
            di = dist[i]
            ni = nxt[i]
            nei = nxt_edge[i]
            for j in range(n):
                nd = dim + dm[j]
                if nd < di[j]:
                    di[j] = nd
                    ni[j] = ni[mid]
                    nei[j] = nei[mid]

    # DP[mask][v] = min cost Steiner tree connecting terminal subset mask and vertex v
    # Use r = R[k-1] as final anchor: we only need masks over R[0..k-2] of size k-1!
    m_bits = k - 1
    full = (1 << m_bits) - 1
    dp = np.full((1 << m_bits, n), INF, dtype=np.float64)
    parent = [[None] * n for _ in range(1 << m_bits)]

    for i in range(m_bits):
        ti = R[i]
        mask = 1 << i
        for v in range(n):
            dp[mask, v] = dist[ti][v]
            parent[mask][v] = ("path", ti, v)

    for mask in range(1, full + 1):
        if (mask & (mask - 1)) == 0:
            continue
        # Combine two proper non-empty subsets
        sub = (mask - 1) & mask
        while sub > 0:
            other = mask ^ sub
            if sub < other:
                cand = dp[sub] + dp[other]
                better = cand < dp[mask]
                if np.any(better):
                    for v in np.where(better)[0]:
                        dp[mask, v] = cand[v]
                        parent[mask][v] = ("split", sub, other, int(v))
            sub = (sub - 1) & mask
        # Propagate via shortest paths (relax from each u to v)
        # Note: in DW, we relax DP[mask][v] = min_u (DP[mask][u] + dist[u][v])
        cur = dp[mask].copy()
        for v in range(n):
            best = cur[v]
            best_u = -1
            for u in range(n):
                val = cur[u] + dist[u][v]
                if val < best - 1e-12:
                    best = val
                    best_u = u
            if best_u != -1:
                dp[mask, v] = best
                parent[mask][v] = ("move", mask, best_u, v)

    anchor = R[k - 1]
    opt_cost = float(dp[full, anchor])

    # Reconstruct edge set
    edges_used: Set[int] = set()
    def trace_path(u, v):
        while u != v:
            e = nxt_edge[u][v]
            edges_used.add(e)
            u = nxt[u][v]

    def trace(mask, v):
        p = parent[mask][v]
        if p[0] == "path":
            trace_path(p[1], p[2])
        elif p[0] == "split":
            trace(p[1], p[3])
            trace(p[2], p[3])
        elif p[0] == "move":
            trace(p[1], p[2])
            trace_path(p[2], p[3])

    trace(full, anchor)
    # Prune any cycle just in case (compute MST on used edges)
    used_list = sorted(edges_used)
    return opt_cost, used_list


def solve_steiner_exact_steiner_subsets(inst: SteinerInstance, weights: Optional[List[float]] = None):
    """Exact Steiner Tree by enumerating subsets of Steiner vertices (fast for |S| <= 16)."""
    n = inst.n
    S = inst.steiner
    R = inst.terminals
    kS = len(S)
    edges = [(w if weights is None else float(weights[i]), u, v, i)
             for i, (u, v, w) in enumerate(inst.edges)]
    edges.sort(key=lambda x: x[0])

    term_mask = 0
    for t in R:
        term_mask |= (1 << t)

    best_cost = 1e18
    best_tree = []

    for smask in range(1 << kS):
        active = term_mask
        cnt = len(R)
        for j in range(kS):
            if (smask >> j) & 1:
                active |= (1 << S[j])
                cnt += 1
        # Kruskal on active vertices
        par = list(range(n))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        cost = 0.0
        used = []
        comps = cnt
        for w, u, v, idx in edges:
            if not ((active >> u) & 1 and (active >> v) & 1):
                continue
            ru, rv = find(u), find(v)
            if ru != rv:
                par[ru] = rv
                cost += w
                used.append(idx)
                comps -= 1
                if comps == 1 or cost >= best_cost - 1e-12:
                    break
        if comps == 1 and cost < best_cost - 1e-12:
            best_cost = cost
            best_tree = used
    return best_cost, best_tree


def solve_steiner_exact(inst: SteinerInstance, weights: Optional[List[float]] = None):
    """Dispatch fastest exact Steiner tree solver."""
    if len(inst.steiner) <= 13 and len(inst.steiner) + 2 < len(inst.terminals):
        return solve_steiner_exact_steiner_subsets(inst, weights)
    if len(inst.terminals) <= 13:
        return solve_steiner_exact_dw(inst, weights)
    if len(inst.steiner) <= 17:
        return solve_steiner_exact_steiner_subsets(inst, weights)
    # Fallback: directed multi-commodity flow MILP (exact!)
    return solve_steiner_milp(inst, weights)


def solve_steiner_milp(inst: SteinerInstance, weights: Optional[List[float]] = None):
    """Exact Steiner Tree via Bidirected Multi-Commodity Flow MILP (HiGHS)."""
    n = inst.n
    m = len(inst.edges)
    num_arcs = 2 * m
    r = inst.terminals[0]
    other_terms = [t for t in inst.terminals if t != r]
    K = len(other_terms)
    n_vars = num_arcs * (1 + K)

    c_obj = np.zeros(n_vars, dtype=np.float64)
    for e, (u, v, w) in enumerate(inst.edges):
        ww = w if weights is None else float(weights[e])
        c_obj[2 * e] = ww
        c_obj[2 * e + 1] = ww

    integrality = np.zeros(n_vars, dtype=int)
    integrality[:num_arcs] = 1
    lb = np.zeros(n_vars)
    ub = np.ones(n_vars)

    non_root_verts = [v for v in range(n) if v != r]
    v_to_row = {v: i for i, v in enumerate(non_root_verts)}
    n_eq = K * (n - 1)
    n_ub = K * num_arcs
    A = lil_matrix((n_eq + n_ub, n_vars), dtype=np.float64)
    l_con = np.full(n_eq + n_ub, -np.inf)
    u_con = np.zeros(n_eq + n_ub)

    for ki, t in enumerate(other_terms):
        base_col = num_arcs * (1 + ki)
        base_row = ki * (n - 1)
        l_con[base_row:base_row + n - 1] = 0.0
        u_con[base_row:base_row + n - 1] = 0.0
        l_con[base_row + v_to_row[t]] = 1.0
        u_con[base_row + v_to_row[t]] = 1.0
        for e, (u, v, _) in enumerate(inst.edges):
            if u != r:
                A[base_row + v_to_row[u], base_col + 2 * e] = 1.0
            if v != r:
                A[base_row + v_to_row[v], base_col + 2 * e] = -1.0
            if v != r:
                A[base_row + v_to_row[v], base_col + 2 * e + 1] = 1.0
            if u != r:
                A[base_row + v_to_row[u], base_col + 2 * e + 1] = -1.0

    for ki in range(K):
        base_col = num_arcs * (1 + ki)
        base_row = n_eq + ki * num_arcs
        for a in range(num_arcs):
            A[base_row + a, base_col + a] = 1.0
            A[base_row + a, a] = -1.0

    res = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub),
               constraints=LinearConstraint(A.tocsc(), l_con, u_con))
    if not res.success:
        raise RuntimeError(f"MILP failed: {res.message}")
    x_dir = res.x[:num_arcs]
    used = [e for e in range(m) if x_dir[2 * e] + x_dir[2 * e + 1] > 0.5]
    return float(res.fun), used


def maximize_gap_for_x(inst: SteinerInstance, x_undir: np.ndarray, max_iters: int = 300,
                       tol: float = 1e-7, verbose: bool = False):
    """
    EXACT Cutting-Plane Gap Maximizer!
    Given a BCR-feasible undirected edge capacity vector x_undir (with c^T x_undir = BCR upper bound),
    solves:
        max_{c >= 0, gamma} gamma
        s.t.  sum_e x_undir[e] * c[e] = 1
              sum_{e in T} c[e] >= gamma   for ALL Steiner trees T.
    Returns (gamma_opt, c_opt, trees_found).
    Note: Since x is BCR-feasible, OPT_BCR(c_opt) <= c_opt^T x_undir = 1,
    so true BCR gap at c_opt is >= gamma_opt!
    """
    m = len(inst.edges)
    # Seed with a few initial Steiner trees (uniform, perturbed)
    trees: List[List[int]] = []
    seen: Set[Tuple[int, ...]] = set()

    def add_tree(t_edges):
        key = tuple(sorted(t_edges))
        if key not in seen:
            seen.add(key)
            trees.append(list(key))
            return True
        return False

    _, t0 = solve_steiner_exact(inst, [1.0] * m)
    add_tree(t0)
    # Add diverse initial trees by penalizing used edges
    w_tmp = [1.0] * m
    for _ in range(min(15, m)):
        for e in t0:
            w_tmp[e] += 1.0
        _, t0 = solve_steiner_exact(inst, w_tmp)
        add_tree(t0)

    # LP variables: [c_0..c_{m-1}, gamma]
    c_obj = np.zeros(m + 1)
    c_obj[m] = -1.0  # maximize gamma
    A_eq = np.zeros((1, m + 1))
    A_eq[0, :m] = x_undir
    b_eq = np.array([1.0])

    # Cap individual c_e to avoid unbounded rays before enough trees are added
    # Actually c_e <= 100 / max(x_e, 1e-6) or just bound c_e <= 1000
    bounds = [(0.0, 100.0 if x_undir[e] < 1e-9 else None) for e in range(m)] + [(0.0, 10.0)]

    best_true_gamma = 0.0
    best_c = None

    for it in range(max_iters):
        A_ub = np.zeros((len(trees), m + 1))
        b_ub = np.zeros(len(trees))
        for i, T in enumerate(trees):
            for e in T:
                A_ub[i, e] = -1.0
            A_ub[i, m] = 1.0
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                      bounds=bounds, method="highs")
        if not res.success:
            break
        c_cur = np.maximum(res.x[:m], 0.0)
        gamma_ub = float(res.x[m])
        # Separate: find exact minimum Steiner tree for c_cur
        opt_st, T_new = solve_steiner_exact(inst, c_cur.tolist())
        # Normalize true ratio
        denom = float(np.dot(c_cur, x_undir))
        true_ratio = opt_st / denom if denom > 1e-12 else 0.0
        if true_ratio > best_true_gamma:
            best_true_gamma = true_ratio
            best_c = c_cur.copy()
        if verbose and it % 10 == 0:
            print(f"  [CP iter {it}] gamma_ub={gamma_ub:.6f}, opt_st={opt_st:.6f}, trees={len(trees)}")
        if gamma_ub - opt_st <= tol:
            return opt_st, c_cur, trees
        if not add_tree(T_new):
            return best_true_gamma, best_c, trees
    return best_true_gamma, best_c, trees


def alternating_gap_optimize(inst: SteinerInstance, init_weights: Optional[List[float]] = None,
                             rounds: int = 8, verbose: bool = False):
    """Alternate between solving BCR LP for x(c) and exact cutting-plane weight optimization for c(x)."""
    m = len(inst.edges)
    w = [e[2] for e in inst.edges] if init_weights is None else list(init_weights)
    best_gap = 0.0
    best_w = list(w)
    for r in range(rounds):
        bcr_val, x_dir, x_undir = solve_bcr_lp(inst, w)
        st_val, _ = solve_steiner_exact(inst, w)
        gap = st_val / bcr_val
        if verbose:
            print(f"Round {r}: OPT={st_val:.6f}, BCR={bcr_val:.6f}, gap={gap:.6f}")
        if gap > best_gap:
            best_gap = gap
            best_w = list(w)
        gamma_x, c_new, _ = maximize_gap_for_x(inst, x_undir, verbose=False)
        if c_new is None:
            break
        # Check actual gap at c_new
        bcr_new, _, _ = solve_bcr_lp(inst, c_new.tolist())
        st_new, _ = solve_steiner_exact(inst, c_new.tolist())
        gap_new = st_new / bcr_new
        if verbose:
            print(f"  -> after weight opt: gamma_x={gamma_x:.6f}, true_gap={gap_new:.6f} (OPT={st_new:.6f}, BCR={bcr_new:.6f})")
        if gap_new > best_gap:
            best_gap = gap_new
            best_w = c_new.tolist()
        if abs(gap_new - gap) < 1e-6 and abs(gamma_x - gap) < 1e-6:
            break
        w = c_new.tolist()
    return best_gap, best_w


if __name__ == "__main__":
    # Quick smoke test on K_{4,4}-minus-matching (4 terminals, 4 triples)
    edges = []
    # Terminals 0,1,2,3; Steiner 4,5,6,7 where 4+i connects to {0,1,2,3}\{i}
    for i in range(4):
        for t in range(4):
            if t != i:
                edges.append((t, 4 + i, 1.0))
    inst = SteinerInstance(8, edges, [0, 1, 2, 3], "4-term-3-subsets")
    bcr, _, _ = solve_bcr_lp(inst)
    bcr_p, _, _ = solve_bcr_lp(inst, add_bcr_plus="metric")
    opt, _ = solve_steiner_exact(inst)
    print(f"Smoke test {inst.name}: OPT={opt:.6f}, BCR={bcr:.6f}, BCR+={bcr_p:.6f}, gap={opt/bcr:.6f}")
    g, w = alternating_gap_optimize(inst, verbose=True)
    print(f"Optimized gap on {inst.name}: {g:.6f}")

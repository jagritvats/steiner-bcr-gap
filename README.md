# Breaking the $6/5$ and $73/60$ Integrality Gap Barriers for the Bidirected Cut Relaxation of Steiner Tree

**Author:** Jagrit Vats (Independent Researcher, Bengaluru, India · [github.com/jagritvats](https://github.com/jagritvats))  
**Repository:** [github.com/jagritvats/steiner-bcr-gap](https://github.com/jagritvats/steiner-bcr-gap)

This repository contains the self-contained verification artifacts and manuscript accompanying *"Breaking the $6/5$ and $73/60$ Integrality Gap Barriers for the Bidirected Cut Relaxation of Steiner Tree via Partition-Lattice Simplex Embeddings."*

Working on partition-profile metric truncations $G_{D, k}$ (induced metric subinstances of the metric closure of Robert Vicari's 2020 Def. 3.3 two-layer integer simplex lattice family $\frac{1}{2D}\mathrm{SI}_{k-1, D}$, with caps $m_{\max} \le D - 1, \ell_{\max}$ and direct $\ell_1$-metric terminal edges; cf. also Vicari's Def. 3.6 capped variant $\mathrm{SI}_{k-1, D, \delta}$ with upper-layer cap $D - \delta$), we adapt the charging/potential framework of CDV (2011) and Vicari (2020, Thm. 3.4) into a direct dual-potential proof for arbitrary above-simplex point clouds ($\mathrm{OPT}_{\mathrm{Steiner}} = \mathrm{OPT}_{\mathcal{BCR}^+_1} = \mathrm{OPT}_{\mathcal{BCR}^+_2} = \mathrm{OPT}_{\mathcal{HYP}} = \mathrm{OPT}_{\mathrm{SimpEmb2}} = k - 1$), prove an exact combinatorial orbit-ratio reduction $(k-1)|\phi| = m(\phi)|\xi|$, and certify in exact rational ($\mathbb{Q}$) and exact-integer arithmetic (avoiding floating-point arithmetic) that Vicari's two-layer simplex family strictly surpasses **both** $6/5 = 1.2$ (already at $k = 20$) and the quasi-bipartite ceiling $73/60 = 1.21666\dots$ (Goemans–Olver–Rothvoß–Zenklusen, STOC 2012) — reaching $\ge 1.21802768$ on finite graphs and $\ge 1.22291124$ asymptotically at $D = 28$ — establishing a strict separation between general $\mathcal{BCR}$ and quasi-bipartite $\mathcal{BCR}$.

---

## Bundled Exact-Rational Certificates (`certs/`)

All **six** bundled JSON primal multi-commodity flow certificates are verified in exact rational arithmetic by the standalone verification script `independent_audit.py` (which re-derives coordinates, metric distances, and orbit multiplicities directly from the graph definition without importing solver code; all upper bounds on $\mathrm{OPT}_{\mathcal{BCR}}$ are rounded up and all lower bounds on the gap are strictly floor-truncated):

| Certificate | Instance $(D, k)$ | Cap | $\mathrm{OPT}_{\mathrm{Steiner}}$ | Exact $\mathrm{OPT}_{\mathcal{BCR}} \le$ | Certified Gap $\ge$ | Notes |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- |
| `certs/cert_smallk_D18_k20.json` | **$G_{18, 20}$** | $m_{\max}{=}10, \ell_{\max}{=}7$ | $19$ | $15.831035$ | **$1.20017426$** | Small terminal count ($k = 20$ suffices, $> 6/5$) |
| `certs/cert_lean_D7_k200.json` | $G_{7, 200}$ | $m_{\max}{=}4$ | $199$ | $165.778092$ | $1.20039987$ | $> 6/5$, exact $\mathbb{Q}$ |
| `certs/cert_lean_D8_k100.json` | $G_{8, 100}$ | $m_{\max}{=}5$ | $99$ | $82.332608$ | $1.20243975$ | $> 6/5$, exact $\mathbb{Q}$ |
| `certs/cert_lean_D8_k200.json` | **$G_{8, 200}$** | $m_{\max}{=}5$ | $199$ | $165.319662$ | **$1.20372857$** | Lean-checked orbit cert. source ($S_X{=}100$ rounded: $\frac{159{,}200{,}000}{132{,}255{,}731} > 1.20372855$) + 67,204-arc 200D check |
| `certs/cert_record_D16_k10000.json` | **$G_{16, 10000}$** | $m_{\max}{=}9$ | $9{,}999$ | $8215.786640$ | **$1.21704718$** | **$> 73/60$**, exact $\mathbb{Q}$ |
| `certs/cert_record_D20_k2000.json` | **$G_{20, 2000}$** | $m_{\max}{=}11, \ell_{\max}{=}7$ | $1{,}999$ | $1641.177809$ | **$1.21802768$** | **Verified finite-graph record ($> 73/60$)** |

Additional manuscript instances can be reproduced via `certify_exact_rational_mcf.py` and `certify_high_record_fast.py`. For the $k \to \infty$ sparse limit LP $\mathrm{SimpEmb}_\infty(D)$ (Theorem 1.5), `sparse_partition_simplex_lp.py --certify-limit` certifies exact-integer LP dual lower bounds in pure Python integer arithmetic for $D \in \{2, \dots, 6\}$ (matching the exact rational optima), $D = 15$ ($1/\lambda^*_\infty(15) \ge \frac{6{,}000{,}000{,}000{,}000}{4{,}927{,}245{,}716{,}141} \ge 1.21771885 > 73/60$), and $D = 28$ ($m_{\max} = 16, \ell_{\max} = 7$, $|\mathcal{P}| = 2{,}551$: $1/\lambda^*_\infty(28) \ge \frac{3{,}500{,}000{,}000{,}000}{2{,}862{,}022{,}906{,}669} \ge 1.22291124$). Intermediate $D$ rows and the continuum Richardson extrapolation ($\approx 1.2325$) remain non-certified floating-point HiGHS exploration.

---

## Verification

### 1. Standalone Verification Script: Concrete Full-Graph Lifting, Exact-Integer Dreyfus–Wagner & 200D Check (`independent_audit.py`)
```bash
pip install -r requirements.txt
python -B -W error independent_audit.py
```
`independent_audit.py` is a standalone verification script (importing no solver code) that re-derives coordinates, metric distances, and orbit multiplicities directly from the graph definition across **three** exact-arithmetic layers:
1. **Exhaustive concrete full-graph lifting** on $(D, k) \in \{(2, 3), (2, 4), (3, 4), (4, 4)\}$ ($|V| = 7, 14, 39, 75$): enumerates every individual vertex $z \in (\frac{1}{D}\mathbb{Z}_{\ge 0})^k$ and every directed arc $(u, v)$ with zero orbit assumptions, lifts the exact rational orbit flows to explicit per-arc variables $x[u, v]$ and $f[t, u, v]$ for all $k - 1$ non-root terminals, and verifies every arc capacity, every vertex flow-conservation equation, exact total cost equality, and **exact-integer Dreyfus–Wagner** $\mathrm{OPT}_{\mathrm{Steiner}} = k - 1$ (scaled by $2D$, with no tolerances; `4/4 PASS`).
2. **Concrete 200-dimensional vertex-by-vertex check on $G_{8, 200}$**: constructs explicit 200-dimensional integer vertices $u \in \mathbb{Z}_{\ge 0}^{200}$ for all $358/358$ active Steiner vertex-orbits, enumerates every concrete sparse neighbor in $G_{8, 200}$, recomputes 200-dimensional $\ell_1$-half distances from scratch, and checks exact rational capacities (both exact JSON and Lean $S_X = 100$ integer-rounded capacities) and exact concrete flow conservation across all **$67{,}204$ concrete directed arcs** (`PASS`).
3. **From-scratch orbit-certificate verification of all 6/6 bundled certificates** (`certs/cert_*.json`, explicitly asserting the exact required 6-filename set): re-derives every vertex-orbit cardinality, explicit representative vectors in $\mathbb{Z}^k$, exact $\ell_1$-half distances, falling-factorial arc-orbit cardinalities, per-arc capacities, and exact flow conservation in Python `fractions.Fraction` arithmetic (`6/6 PASS`).

### 2. Exact-Integer Asymptotic Limit LP Dual Certifier (`sparse_partition_simplex_lp.py`)
```bash
python -B -W error sparse_partition_simplex_lp.py --certify-limit            # D = 2..6, 15, and 28 (~2.5 min)
python -B -W error sparse_partition_simplex_lp.py --certify-limit --max-d 15 # D = 2..6 and 15 (< 1s; run in CI)
```
Constructs the exact integer-coefficient sparse limit LP $\mathrm{SimpEmb}_\infty(D)$ (with explicit $\lambda \le 1$ constraint), repairs the HiGHS dual into an exact nonnegative integer vector $Y \in \mathbb{Z}_{\ge 0}^m$, and verifies $Y \ge 0$ and $(A^\top Y)_j \ge \mathrm{scale} \cdot c_j$ for every column $j$ from scratch in pure Python `int` arithmetic. By elementary weak LP duality and Theorem 1.5, this proves unconditionally that $\liminf_{k \to \infty} \mathrm{OPT}_{\mathrm{Steiner}}(G_{15, k}) / \mathrm{OPT}_{\mathcal{BCR}}(G_{15, k}) \ge 1.21771885 > 73/60$ and $\liminf_{k \to \infty} \mathrm{OPT}_{\mathrm{Steiner}}(G_{28, k}) / \mathrm{OPT}_{\mathcal{BCR}}(G_{28, k}) \ge 1.22291124$.

### 3. Pure-Core Lean 4.36.0 Orbit-Certificate Kernel Check (`BCRGapBreakthrough.lean`)
```bash
lean BCRGapBreakthrough.lean
```
`BCRGapBreakthrough.lean` is a standalone **768-line** Lean 4.36.0 file with **no Mathlib imports**, **no `sorry`**, **no `native_decide`**, and **no custom axioms**, generated deterministically from `certs/cert_lean_D8_k200.json` by `generate_lean4_proof.py`.

**Exact verification boundaries:**
- **Kernel-checked in `BCRGapBreakthrough.lean`:**
  - `universal_steiner_and_bcr_plus_lower_bound`: the algebraic weighted-arc potential identity and coordinatewise lower bound for all $k, D, W \in \mathbb{N}$ (axioms: `[propext, Quot.sound]`).
  - `capacity_orbit_reduction`: the 3-line integer cancellation step $(k - 1)|\phi| = m|\xi| \land S_X(k - 1)\tilde{f} \le m\tilde{x} \implies S_X \tilde{f} |\xi| \le \tilde{x}|\phi|$ (axioms: `[propext, Quot.sound]`).
  - `gc3_master_bcr_gap_certificate`: a single master conjunction theorem for $G_{8, 200}$ ($42$ profiles, $360$ active $S_{k-2}$-vertex-orbits, $250$ active $X$-orbits, $456$ active $F$-orbits, $M = 5000, S_X = 100$) bundling **all ten** boolean certificate checkers (`checkProfilesAboveSimplex`, `checkProfilesStrictlyDistinct`, `checkV8StrictlyDistinct`, `checkEndpoints`, `checkXOrbitDirs`, `checkXOrbitsStrictlyDistinct`, `checkXOrbitCosts`, `checkFOrbitGeometryAndCapacity`, `checkFOrbitsStrictlySorted`, and `checkFlowConservation` via error-propagating `SparseTree` verified by `SparseTree.isDepth`) together with `totalScaledBCRCost = 1322557310`, `totalScaledOPT = 1592000000`, `6 * totalScaledBCRCost < 5 * totalScaledOPT`, and `12037 * totalScaledBCRCost < 10000 * totalScaledOPT` (standard Lean axioms `[propext, Classical.choice, Quot.sound]`; zero custom axioms, zero `sorry`, zero `native_decide`).
- **Outside Lean 4 scope (proved in `paper.tex` and verified in Python):**
  - `BCRGapBreakthrough.lean` does **not** formalize finite graphs, Steiner trees, $\mathcal{BCR}$ cut polytopes, max-flow/min-cut equivalence, or the $S_{k-1}/S_{k-2}$ group-action orbit-lifting bridge; those mathematical steps are proved on paper in Sections 3–4 of `paper.tex` and concretely verified without orbit assumptions by the standalone verification script `independent_audit.py` (including all $67{,}204$ concrete directed arcs on $G_{8, 200}$).
  - Larger finite certificates (including $G_{18, 20} \ge 1.20017426$, $G_{16, 10000} \ge 1.21704718 > 73/60$, and $G_{20, 2000} \ge 1.21802768 > 73/60$) are verified in exact rational Python `fractions.Fraction` arithmetic by `independent_audit.py`, and the exact-$\mathbb{Q}$ asymptotic dual bounds for $D = 15$ ($\ge 1.21771885 > 73/60$) and $D = 28$ ($\ge 1.22291124$) are certified in pure Python integer arithmetic by `sparse_partition_simplex_lp.py --certify-limit`, not compiled into Lean 4.
  - Other intermediate $D$ rows of $\mathrm{SimpEmb}_\infty(D)$ and the continuum Richardson extrapolation ($\approx 1.2325$) come from floating-point HiGHS LP solves and are explicitly treated as non-certified numerical exploration.

---

## Contents

- `paper.tex`, `paper.pdf` — LaTeX source and compiled manuscript
- `BCRGapBreakthrough.lean` — Standalone 768-line pure-core Lean 4.36.0 orbit-certificate kernel check for $G_{8, 200}$ (`gc3_master_bcr_gap_certificate`)
- `generate_lean4_proof.py` — Deterministic generator from `certs/cert_lean_D8_k200.json` to `BCRGapBreakthrough.lean`
- `independent_audit.py` — Standalone verification script (no solver imports): 4 concrete full-graph lifts with exact-integer Dreyfus–Wagner, 67,204-arc 200D $G_{8, 200}$ check, and explicit 6/6 bundled JSON certificate checks
- `sparse_partition_simplex_lp.py` — Sparse limit LP $\mathrm{SimpEmb}_\infty(D)$ solver and exact-integer LP dual certifier (`--certify-limit`) for $D = 2..6$, $D = 15$ ($> 73/60$), and $D = 28$ ($\ge 1.22291124$)
- `certify_high_record_fast.py` — Factorial-free exact-$\mathbb{Q}$ primal certifier for large-$k$/high-$D$ finite graphs (including $G_{18, 20}$ and $G_{20, 2000}$)
- `certify_exact_rational_mcf.py`, `bcr_lab.py` — Supporting exact-$\mathbb{Q}$ primal certifier and Steiner tree lab
- `certs/` — Six bundled self-contained JSON primal MCF certificates + `certs/README.md`
- `.github/workflows/verify.yml` — Automated CI running `python -B -W error independent_audit.py`, `python -B -W error sparse_partition_simplex_lp.py --certify-limit --max-d 15`, and Lean 4.36.0 kernel + axiom checks
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `requirements.txt` — Citation, archival, and dependency metadata

## AI-Assistance Disclosure
Large language models assisted during the exploratory phase with literature cross-checking, computational search, verification-script scaffolding, and LaTeX exposition. All proofs, derivations, and references were checked by the author, and every finite-graph certificate, asymptotic dual bound, and algebraic claim is verified by deterministic exact integer/rational arithmetic (`independent_audit.py`, `sparse_partition_simplex_lp.py --certify-limit`) and the Lean 4.36.0 kernel (`BCRGapBreakthrough.lean`).

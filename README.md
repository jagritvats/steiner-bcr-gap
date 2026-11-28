# Breaking the $6/5$ and $73/60$ Integrality Gap Barriers for the Bidirected Cut Relaxation of Steiner Tree

**Author:** Jagrit Vats (Independent Researcher, Bengaluru, India · [github.com/jagritvats](https://github.com/jagritvats))  
**Repository:** [github.com/jagritvats/steiner-bcr-gap](https://github.com/jagritvats/steiner-bcr-gap)

This repository contains the self-contained verification artifacts and manuscript accompanying *"Breaking the $6/5$ and $73/60$ Integrality Gap Barriers for the Bidirected Cut Relaxation of Steiner Tree via Partition-Lattice Simplex Embeddings."*

We introduce the **Two-Layer Partition-Lattice Above-Simplex** family $G_{D, k}$, prove unconditionally that every instance is MST-optimal ($\mathrm{OPT}_{\mathrm{Steiner}} = \mathrm{OPT}_{\mathcal{BCR}^+_1} = \mathrm{OPT}_{\mathcal{BCR}^+_2} = \mathrm{OPT}_{\mathcal{HYP}} = \mathrm{OPT}_{\mathrm{SimpEmb2}} = k - 1$), and certify explicit finite-graph primal multi-commodity flows strictly surpassing both Vicari's $6/5 = 1.2$ barrier and the quasi-bipartite ceiling $73/60 = 1.21666\dots$ (Goemans–Olver–Rothvoß–Zenklusen, STOC 2012), establishing a strict separation between general $\mathcal{BCR}$ and quasi-bipartite $\mathcal{BCR}$.

---

## Bundled Zero-Float Certificates (`certs/`)

All **six** bundled JSON primal multi-commodity flow certificates are independently audited with zero floating-point operations by `independent_audit.py`:

| Certificate | Instance $(D, k)$ | Cap | $\mathrm{OPT}_{\mathrm{Steiner}}$ | Exact $\mathrm{OPT}_{\mathcal{BCR}} \le$ | Certified Gap $\ge$ | Notes |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- |
| `certs/cert_smallk_D18_k20.json` | **$G_{18, 20}$** | $m_{\max}{=}10, \ell_{\max}{=}7$ | $19$ | $15.831034$ | **$1.20017426$** | Smallest terminal count ($k = 20$, $> 6/5$) |
| `certs/cert_lean_D7_k200.json` | $G_{7, 200}$ | $m_{\max}{=}4$ | $199$ | $165.778091$ | $1.20039987$ | $> 6/5$, exact $\mathbb{Q}$ |
| `certs/cert_lean_D8_k100.json` | $G_{8, 100}$ | $m_{\max}{=}5$ | $99$ | $82.332607$ | $1.20243976$ | $> 6/5$, exact $\mathbb{Q}$ |
| `certs/cert_lean_D8_k200.json` | **$G_{8, 200}$** | $m_{\max}{=}5$ | $199$ | $165.319661$ | **$1.20372857$** | Lean 4.36.0 source ($S_X{=}100$ rounded: $\frac{159{,}200{,}000}{132{,}255{,}731} > 1.20372855$) + 67,204-arc 200D audit |
| `certs/cert_record_D16_k10000.json` | **$G_{16, 10000}$** | $m_{\max}{=}9$ | $9{,}999$ | $8215.786640$ | **$1.21704718$** | **$> 73/60$**, exact $\mathbb{Q}$ |
| `certs/cert_record_D20_k2000.json` | **$G_{20, 2000}$** | $m_{\max}{=}11, \ell_{\max}{=}7$ | $1{,}999$ | $1641.177809$ | **$1.21802768$** | **Audited finite-graph record ($> 73/60$)** |

Additional manuscript instances can be reproduced via `certify_exact_rational_mcf.py` and `certify_high_record_fast.py`. For the $k \to \infty$ sparse limit LP $\mathrm{SimpEmb}_\infty(D)$ (Theorem 1.5), `sparse_partition_simplex_lp.py` reproduces both the exact rational optima for $D \in \{2, \dots, 6\}$ and the non-certified floating-point HiGHS exploration for $D \in \{7, \dots, 28\}$ (reaching $1.22291125$ at $D = 28$, Richardson continuum extrapolation $\approx 1.2325$).

---

## Independent Verification

### 1. Zero-Float Python Auditor, Concrete Full-Graph Lifting & 200D Audit (`independent_audit.py`)
```bash
pip install -r requirements.txt
python -B -W error independent_audit.py
```
`independent_audit.py` runs **three** independent zero-float audit layers:
1. **Exhaustive concrete full-graph lifting audit** on $(D, k) \in \{(2, 3), (2, 4), (3, 4), (4, 4)\}$ ($|V| = 7, 14, 39, 75$): enumerates every individual vertex $z \in (\frac{1}{D}\mathbb{Z}_{\ge 0})^k$ and every directed arc $(u, v)$ with zero orbit assumptions, lifts the exact rational orbit flows to explicit per-arc variables $x[u, v]$ and $f[t, u, v]$ for all $k - 1$ non-root terminals, and verifies every arc capacity, every vertex flow-conservation equation, exact total cost equality, and exact Dreyfus–Wagner $\mathrm{OPT}_{\mathrm{Steiner}} = k - 1$ (`4/4 PASS`).
2. **Concrete 200-dimensional vertex-by-vertex lifting audit on $G_{8, 200}$**: constructs explicit 200-dimensional integer vertices $u \in \mathbb{Z}_{\ge 0}^{200}$ for all $358/358$ active Steiner vertex-orbits, enumerates every concrete sparse neighbor in $G_{8, 200}$, recomputes 200-dimensional $\ell_1$-half distances from scratch, and checks exact rational capacities (both exact JSON and Lean $S_X = 100$ integer-rounded capacities) and exact concrete flow conservation across all **$67{,}204$ concrete directed arcs** (`PASS`).
3. **Independent zero-float orbit-certificate audit of all 6/6 bundled certificates** (`certs/cert_*.json`): re-derives every vertex-orbit cardinality, explicit representative vectors in $\mathbb{Z}^k$, exact $\ell_1$-half distances, falling-factorial arc-orbit cardinalities, per-arc capacities, and exact flow conservation in Python `fractions.Fraction` arithmetic (`6/6 PASS`).

### 2. Pure-Core Lean 4.36.0 Kernel Check (`BCRGapBreakthrough.lean`)
```bash
lean BCRGapBreakthrough.lean
```
`BCRGapBreakthrough.lean` is a standalone **768-line** Lean 4.36.0 file with **no Mathlib imports**, **no `sorry`**, **no `native_decide`**, and **no custom axioms**, generated deterministically from `certs/cert_lean_D8_k200.json` by `generate_lean4_proof.py`.

**Exact verification boundaries (100% honest scope):**
- **Kernel-checked in `BCRGapBreakthrough.lean`:**
  - `universal_steiner_and_bcr_plus_lower_bound`: the algebraic weighted-arc potential identity and coordinatewise lower bound for all $k, D, W \in \mathbb{N}$ (axioms: `[propext, Quot.sound]`).
  - `capacity_orbit_reduction`: the 3-line integer cancellation step $(k - 1)|\phi| = m|\xi| \land S_X(k - 1)\tilde{f} \le m\tilde{x} \implies S_X \tilde{f} |\xi| \le \tilde{x}|\phi|$ (axioms: `[propext, Quot.sound]`).
  - `gc3_master_bcr_gap_certificate`: a single master conjunction theorem for $G_{8, 200}$ ($42$ profiles, $360$ active $S_{k-2}$-vertex-orbits, $250$ active $X$-orbits, $456$ active $F$-orbits, $M = 5000, S_X = 100$) bundling **all ten** boolean certificate checkers (`checkProfilesAboveSimplex`, `checkProfilesStrictlyDistinct`, `checkV8StrictlyDistinct`, `checkEndpoints`, `checkXOrbitDirs`, `checkXOrbitsStrictlyDistinct`, `checkXOrbitCosts`, `checkFOrbitGeometryAndCapacity`, `checkFOrbitsStrictlySorted`, and `checkFlowConservation` via error-propagating `SparseTree` verified by `SparseTree.isDepth`) together with `totalScaledBCRCost = 1322557310`, `totalScaledOPT = 1592000000`, `6 * totalScaledBCRCost < 5 * totalScaledOPT`, and `12037 * totalScaledBCRCost < 10000 * totalScaledOPT` (zero axioms on all concrete certificate theorems).
- **Outside Lean 4 scope (proved in `paper.tex` and audited in Python):**
  - `BCRGapBreakthrough.lean` does **not** formalize finite graphs, Steiner trees, $\mathcal{BCR}$ cut polytopes, max-flow/min-cut equivalence, or the $S_{k-1}/S_{k-2}$ group-action orbit-lifting bridge; those mathematical steps are proved on paper in Sections 3–4 of `paper.tex` and concretely audited without orbit assumptions in `independent_audit.py` (including all $67{,}204$ concrete directed arcs on $G_{8, 200}$).
  - Larger finite certificates (including $G_{18, 20} \ge 1.20017426$, $G_{16, 10000} \ge 1.21704718 > 73/60$, and $G_{20, 2000} \ge 1.21802768 > 73/60$) are audited in zero-float Python `fractions.Fraction` arithmetic by `independent_audit.py`, not compiled into Lean 4.
  - The $D \ge 7$ asymptotic $\mathrm{SimpEmb}_\infty(D)$ values ($1.22291125$ at $D = 28$) come from floating-point HiGHS LP solves and are explicitly treated as non-certified numerical exploration.

---

## Contents

- `paper.tex` — Complete LaTeX manuscript
- `BCRGapBreakthrough.lean` — Standalone 768-line pure-core Lean 4.36.0 kernel check for $G_{8, 200}$ (`gc3_master_bcr_gap_certificate`)
- `generate_lean4_proof.py` — Deterministic generator from `certs/cert_lean_D8_k200.json` to `BCRGapBreakthrough.lean`
- `independent_audit.py` — Independent zero-float auditor: 4 concrete full-graph lifts, 67,204-arc 200D $G_{8, 200}$ audit, and 6/6 bundled JSON certificate checks
- `certify_high_record_fast.py` — Factorial-free exact-$\mathbb{Q}$ primal certifier for large-$k$/high-$D$ finite graphs (including $G_{18, 20}$ and $G_{20, 2000}$)
- `certify_exact_rational_mcf.py`, `bcr_lab.py`, `sparse_partition_simplex_lp.py` — Supporting exact-$\mathbb{Q}$ primal certifier, exact Dreyfus–Wagner solver, and sparse $\mathrm{SimpEmb}$ LP module
- `certs/` — Six bundled self-contained JSON primal MCF certificates + `certs/README.md`
- `.github/workflows/verify.yml` — Automated CI running both `python -B -W error independent_audit.py` and Lean 4.36.0 kernel + axiom auditing
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `requirements.txt` — Citation, archival, and dependency metadata

## AI-Assistance Disclosure
Large language models assisted during the exploratory phase with literature cross-checking, computational search, verification-script scaffolding, and LaTeX exposition. All proofs, derivations, and references were independently audited by the author, and every finite-graph certificate and algebraic claim is independently verified by deterministic exact rational arithmetic (`independent_audit.py`) and the Lean 4.36.0 kernel (`BCRGapBreakthrough.lean`).

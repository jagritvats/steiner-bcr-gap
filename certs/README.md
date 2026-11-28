# Bundled Zero-Float Exact Rational (`Q`) Primal MCF Certificates

This directory stores self-contained JSON primal multi-commodity flow certificates for finite partition-profile truncations $G_{D, k}$ of Vicari's (2020, Def. 3.3 & Def. 3.6) two-layer integer simplex lattice family $\mathrm{SI}_{k-1, D}$ (scaled by $1/(2D)$), verified independently with zero floating-point operations by `../independent_audit.py` and compiled to Lean 4.36.0 by `../generate_lean4_proof.py`.

- `cert_lean_D7_k200.json`: $G_{7, 200}$ ($m_{\max} = 4, M = 10000$, gap $\ge 1.20039987 > 6/5$)
- `cert_lean_D8_k100.json`: $G_{8, 100}$ ($m_{\max} = 5, M = 10000$, gap $\ge 1.20243975 > 6/5$)
- `cert_lean_D8_k200.json`: $G_{8, 200}$ ($m_{\max} = 5, M = 5000$, exact pre-rounding gap $\ge 1.20372857$; Lean 4.36.0 $S_X = 100$ rounded gap $\ge 1.20372855 > 12037/10000 > 6/5$ + 200-dim 67,204-arc concrete audit)
- `cert_record_D16_k10000.json`: $G_{16, 10000}$ ($m_{\max} = 9, M = 10^9$, gap $\ge 1.21704718 > 73/60$)
- `cert_record_D20_k2000.json`: $G_{20, 2000}$ ($m_{\max} = 11, \ell_{\max} = 7, M = 10^9$, gap $\ge 1.21802768 > 73/60$; highest finite-graph record)
- `cert_smallk_D18_k20.json`: $G_{18, 20}$ ($m_{\max} = 10, \ell_{\max} = 7, M = 10^9$, gap $\ge 1.20017426 > 6/5$; $k = 20$ suffices)

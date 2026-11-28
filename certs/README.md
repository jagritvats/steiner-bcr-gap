# Bundled Exact Rational (`Q`) Primal MCF Certificates

This directory stores self-contained JSON primal multi-commodity flow certificates for finite partition-profile metric truncations $G_{D, k}$ (induced metric subinstances of the metric closure of Vicari's 2020 Def. 3.3 two-layer integer simplex lattice family $\frac{1}{2D}\mathrm{SI}_{k-1, D}$), verified in exact rational arithmetic (without floating-point operations) by the standalone verification script `../independent_audit.py` and compiled into the Lean 4.36.0 orbit certificate by `../generate_lean4_proof.py`.

- `cert_lean_D7_k200.json`: $G_{7, 200}$ ($m_{\max} = 4, M = 10000$, gap $\ge 1.20039987 > 6/5$)
- `cert_lean_D8_k100.json`: $G_{8, 100}$ ($m_{\max} = 5, M = 10000$, gap $\ge 1.20243975 > 6/5$)
- `cert_lean_D8_k200.json`: $G_{8, 200}$ ($m_{\max} = 5, M = 5000$, exact pre-rounding gap $\ge 1.20372857$; Lean 4.36.0 $S_X = 100$ rounded orbit certificate gap $\ge 1.20372855 > 12037/10000 > 6/5$ + 200-dim 67,204-arc concrete check)
- `cert_record_D16_k10000.json`: $G_{16, 10000}$ ($m_{\max} = 9, M = 10^9$, gap $\ge 1.21704718 > 73/60$)
- `cert_record_D20_k2000.json`: $G_{20, 2000}$ ($m_{\max} = 11, \ell_{\max} = 7, M = 10^9$, gap $\ge 1.21802768 > 73/60$; highest finite-graph record)
- `cert_smallk_D18_k20.json`: $G_{18, 20}$ ($m_{\max} = 10, \ell_{\max} = 7, M = 10^9$, gap $\ge 1.20017426 > 6/5$; $k = 20$ suffices)

# TriBody Special Series Vol. I - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0 (`TriBodyVol1` + `TriBodyVol1Audit`) standalone formal verification archive for *Unclamped 106-Bit Multi-Body Regularization and Dirac Constraint Preservation* (`v1.8-Quad-Ratified-Final`):

- **Preprint DOI:** https://doi.org/10.5281/zenodo.24883017
- **Companion Software DOI:** https://doi.org/10.5281/zenodo.24912920
- **Upstream Lean Foundry Anchor:** https://doi.org/10.5281/zenodo.24883898
- **Kernel Audit:** **40 / 40 audited `TriBodyVol1` theorems (`KERNEL_ONLY`, 0 `sorry`, 0 `SAT_LRAT_CERT`, 0 `native_decide`)**

## Five Core Paper Contracts
1. `TriBodyVol1.dirac_sphere_orthogonal_preservation` (`TriBodyVol1.DiracAndBF`)
2. `TriBodyVol1.burdet_ferrandiz_exact_harmonic_energy` (`TriBodyVol1.DiracAndBF`)
3. `TriBodyVol1.yoshida4_order_and_cbrt2_certified` (`TriBodyVol1.MikkolaAndYoshida`)
4. `TriBodyVol1.ks_bilinear_involution_zero` (`TriBodyVol1.KustaanheimoStiefel`)
5. `TriBodyVol1.battin_encke_and_triangular_closure_exact` (`TriBodyVol1.PNTAndGeodesy`)

## Modules (7 Submodules + Audit)
- `TriBodyVol1.Core`: `Vec3`, `Vec4`, `Mat2`, `QSqrt15`, `Q2Cbrt`, `fact`, rational and field core helpers.
- `TriBodyVol1.EFTAndTrig`: Knuth `TwoSum`, 53-bit Veltkamp-Dekker `TwoProd`, `sinCosDD` quadruple doubling, signed `mod 4`, degree-15/14 Taylor remainder bounds (`< 5.5e-35 < 2^-106`).
- `TriBodyVol1.DiracAndBF`: `M_BF^20` Jacobi-focal lift, Dirac bracket `{Phi_1, Phi_2} = 2`, BF-`S^2` orthonormal lift, harmonic energy identity, degree-5 GL3 quadrature in `Q[sqrt(15)]`.
- `TriBodyVol1.MikkolaAndYoshida`: `Q[2^(1/3)]` Yoshida-4 order, Newton-Raphson `cbrt2` 106-bit contraction, `DD_CBRT2`, Mikkola `log H` reversibility & exact 2-body energy conservation, Tao extended coupling.
- `TriBodyVol1.KustaanheimoStiefel`: Hopf norm, `L(u)L^T(u) = ||u||^2 I_3`, anti-diagonal skew matrix, `J_B = 0` harmonic preservation, piecewise lift right-inverse.
- `TriBodyVol1.PNTAndGeodesy`: Inductive `Sp(2,R)` Stormer-Verlet `det = 1`, Battin-Encke identity, `10 um` equatorial geoid floor, `M_BF^14` triangular closure.
- `TriBodyVol1.SymplecticAndJacobi4Body`: 4-body Jacobi kinetic & angular momentum diagonalization, `Sp(2,R) cap SO(2)` rotation group law, Yoshida-4 reversibility & BCH order-4 cancellation, Burrau/Caledonian/Fig-8 certificates, `87Sr` geodesy & `L_TCL` parity.

## Build & Verify
```bash
lake build && lake exe tribody_vol1_audit && lake env leanchecker -v TriBodyVol1
sha256sum -c SHA256SUMS
```
# TriBody-Vol1-Lean-Verification-Final

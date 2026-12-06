# Formalization & Audit Notes

This note records scope precisions, kernel-checked `decide` disclosures, imported Mathlib foundations, and cited-theorem boundaries for the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *The projective Lichnerowicz--Obata conjecture holds in every signature*.

## 1. Registry Scope vs. Full Library Scope

- **Palomar Registry (`lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean`, `lean/comparator.json`, 6 targets):** compares strictly the six complete geometric and differential-algebraic Part I theorems (`theorem_1_2_sharpness`, `proposition_1_5_noncompact`, `proposition_6_1_vsi_all_orders`, `proposition_6_1_smooth_base`, `proposition_6_1_nabla_lambda`, `proposition_6_1_k4_weyl`), all proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`).
- **Companion Full Library (`ProjectiveLO.Paper.Theorems`, `comparator/Challenge.lean`, `comparator/comparator.json`, 14 targets):** includes the six Part I theorems above, six standalone unconditional core analytic/algebraic engines of Proposition 1.4 and Sections 2--5 (excluded from `RegistryChallenge.lean` because they isolate algebraic/ODE/matrix cores rather than full manifold theorems), and two explicitly parameterized Part III global declarations (`theorem_1_1_main`, `corollary_1_3_groups`).

## 2. Statement & Proof-Route Precisions

1. **Theorem 1.2 (`Defs/Heisenberg.lean`, `Proofs/Heisenberg.lean`):** Non-constant sectional curvature is proved on the totally geodesic $M^3$ factor (`∀ κ, ¬ HasConstSectCurvHeis (heisSigma p) κ`), which directly rules out constant sectional curvature on the full product $M^3 \times T^{n-3}$ for every $n \ge 3$.
2. **Proposition 1.5 & Section 7 (`Defs/NoncompactModel.lean`, `Proofs/NoncompactModel.lean`):**
   - `warpGamma`, Sinjukov compatibility, and $\mathcal{L}_v \nabla$ are proved for every constant symmetric matrix $g_0$ (modeling a flat base or normal coordinates at a point rather than a curved base $g_0(y)$).
   - `warpSectCurvMixed` and `warpSectCurvHoriz` take the standard warped-product curvature formulas ($-f''/f$ and $(K_{g_0} - \cos^2 t)/\sin^2 t$) as definitions rather than re-deriving them from the Riemann tensor of `gWarp`, mirroring the paper's citation of standard warped-product formulas.
3. **Part II core engines (`Defs/CoreEngines.lean`, `Proofs/Section2and3.lean`, `Proofs/Section4andProp14.lean`, `Proofs/Section5a.lean`, `Proofs/Section5b.lean`):**
   - `lemma_2_1_canonical_reduction` proves trace elimination and quadratic square completion assuming $\beta \neq 0$ (without proving the manifold non-constant spectrum or $\beta \neq 0$ steps of Lemma 2.1).
   - `lemma_3_1_spectral_riccati_and_bezout` proves the real/complex Riccati ODE blowup/lock, trace-projector identity $\operatorname{tr}(DP \cdot A) = 0$, and Bézout real-eigenvector vanishing (without formalizing the manifold Riesz contour integral or compactness maximizer on $M$).
   - `proposition_1_4_lorentzian_surface_core` formalizes the eight $2 \times 2$ linear-algebraic and sign-obstruction lemmas supporting Proposition 1.4 (without a smooth Lorentzian surface manifold).
4. **Part III global closure (`Defs/GlobalModel.lean`, `Proofs/GlobalClosure.lean`):**
   - `ClosedConnectedManifold` carries `IsNotRoundSphereQuotient : Prop` as an intrinsic field on `M`, so `ExternalLiterature.matveev_2007_definite` applies strictly to closed definite manifolds satisfying `M.IsNotRoundSphereQuotient`.
   - `theorem_1_1_main` directly invokes four Part II engine results (`lemma_3_1.1`, `theorem_4_2_and_4_3.2.2.2`, `section_5_1.2.2.1`/`.2.2.2.2.2`, and `section_5_2.2.1`), while the remaining Part II engines are proved as standalone theorems in `ProjectiveLO.Paper.Theorems`.

## 3. Kernel-Checked `decide` & Imported Mathlib Results

- **Zero `native_decide`** anywhere in the repository (enforced by `scripts/audit.py --scan`).
- **Kernel-checked `decide`:** used in `ProjectiveLO/Proofs/VSIBlock.lean` (lines `1981`--`2022`) to verify finite integer/rational coefficient tables for the `16` $k = 4$ Ricci entries and `256` $k = 4$ Weyl entries (algebraically bridged to the real tensor definitions), and in `ProjectiveLO/Proofs/Heisenberg.lean` (line `41`) and `RegistrySolution.lean` for the single group commutator identity `gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1`.
- **Key imported Mathlib theorems:** `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.hasDerivAt_arcsin`, `MvPolynomial.pderiv`, `AddCircle`/`Quotient` `CompactSpace` and `ConnectedSpace`, `IsCompact.exists_isMaxOn`, Rolle's theorem `exists_deriv_eq_zero`, and `IsCoprime`/`Polynomial.aeval`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

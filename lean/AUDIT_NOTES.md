# Formalization & Audit Notes

This note records scope precisions, kernel-checked `decide` disclosures, imported Mathlib foundations, and cited-theorem boundaries for the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *The projective Lichnerowicz--Obata conjecture holds in every signature*.

## 1. Registry Scope vs. Full Library Scope

- **Palomar Registry (`lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean`, `lean/comparator.json`, 1 target):** compares strictly the arbitrary-dimension, 100%-unconditional Section 5.1 divided-difference rigidity and $r_{\max} = 2$ Gaussian curvature blowup theorem (`section_5_1_divided_difference_and_rmax2_blowup`), proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom Lean axioms, zero external hypotheses, and zero `decide`.
- **Companion Full Library (`ProjectiveLO.Paper.Theorems`, `comparator/Challenge.lean`, `comparator/comparator.json`, 14 targets):** includes the registered Section 5.1 theorem above, three companion unconditional Sections 3--5 core obstructions (`lemma_3_1_spectral_riccati_and_bezout`, `theorem_4_2_and_4_3_single_block_max_principle`, `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno`), the six unconditional Part I sharpness & all-orders VSI declarations (`theorem_1_2_sharpness`, `proposition_1_5_noncompact`, `proposition_6_1_vsi_all_orders`, `proposition_6_1_smooth_base`, `proposition_6_1_nabla_lambda`, `proposition_6_1_k4_weyl`), two additional unconditional algebraic cores (`lemma_2_1_canonical_reduction`, `proposition_1_4_lorentzian_surface_core`), and two explicitly parameterized Part III global declarations (`theorem_1_1_main`, `corollary_1_3_groups`).

## 2. Statement & Proof-Route Precisions

1. **Registered Section 5.1 target & companion Sections 3--5 core obstructions (`lean/RegistryChallenge.lean` [Section 5.1 only], `Defs/CoreEngines.lean`, `Proofs/Section2and3.lean`, `Proofs/Section4andProp14.lean`, `Proofs/Section5a.lean`, `Proofs/Section5b.lean`):**
   - `section_5_1_divided_difference_and_rmax2_blowup` *(registered in `RegistryChallenge.lean`)* proves Levi-Civita ODE integration, constant equality $a_i = a_j$, divided-difference exponent bounds $-2 < C < 1 - r$ forcing $r = 2$, exact diagonal Gaussian curvature identity, two-step Rolle trapezoid remainder $F'''(\xi)/24$, and curvature blowup on $U_2$ (omitting manifold derivation of the local Levi-Civita chart).
   - `lemma_3_1_spectral_riccati_and_bezout` *(companion library core)* proves the real/complex Riccati ODE lock and escape, matrix trace-projector identity $\operatorname{tr}(DP \cdot A) = 0$, and Bézout real-eigenvector vanishing (omitting the manifold Riesz contour integral and compactness maximizer on $M$).
   - `theorem_4_2_and_4_3_single_block_max_principle` *(companion library core)* proves the exact Bolsinov--Matveev single-block polynomial evaluation for arbitrary $k \ge 2$ and $\chi_{\mathrm{rem}} \in \mathbb{R}[X]$, realness/conjugate-pair positivity, and abstract compact-space maximum-principle contradiction (omitting manifold derivation of the local Bolsinov--Matveev chart).
   - `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno` *(companion library core)* proves the volume-density $C = -1$ lock, canonical Jordan-block bivector commutator and centralizer quotient reduction, Möbius-flow eigenvalue divergence, clopen trace denominators, and Gallot--Tanno algebraic identity (omitting smooth-manifold curvature-operator reduction to the local chart and the cited Matveev--Mounoud 2010 global Gallot--Tanno theorem).
2. **Companion library Part I & algebraic cores (outside `RegistryChallenge.lean`):**
   - `theorem_1_2_sharpness`: non-constant sectional curvature is proved on the totally geodesic $M^3$ factor (`∀ κ, ¬ HasConstSectCurvHeis (heisSigma p) κ`), ruling out constant sectional curvature on $M^3 \times T^{n-3}$ for all $n \ge 3$.
   - `proposition_1_5_noncompact`: `warpGamma`, Sinjukov compatibility, and $\mathcal{L}_v \nabla$ are proved for every constant symmetric matrix $g_0$, and `warpSectCurvMixed` / `warpSectCurvHoriz` take standard warped-product curvature formulas as definitions.
   - `lemma_2_1_canonical_reduction` assumes $\beta \neq 0$; `proposition_1_4_lorentzian_surface_core` formalizes the eight $2 \times 2$ linear-algebraic and sign-obstruction lemmas supporting Proposition 1.4.
3. **Part III global closure (`Defs/GlobalModel.lean`, `Proofs/GlobalClosure.lean`):**
   - `ClosedConnectedManifold` carries `IsNotRoundSphereQuotient : Prop` as an intrinsic field on `M`, so `ExternalLiterature.matveev_2007_definite` applies strictly to closed definite manifolds satisfying `M.IsNotRoundSphereQuotient`.
   - `theorem_1_1_main` directly invokes all four Sections 3--5 engines (including the registered Section 5.1 engine): `lemma_3_1.1`, `theorem_4_2_and_4_3.2.2.2`, `section_5_1.2.2.1`/`.2.2.2.2.2`, and `section_5_2.2.1`.

## 3. Kernel-Checked `decide` & Imported Mathlib Results

- **Zero `native_decide`** anywhere in the repository (enforced by `scripts/audit.py --scan`), and **zero `decide`** in `RegistryChallenge.lean` or `RegistrySolution.lean`.
- **Kernel-checked `decide` (companion library only):** used in `ProjectiveLO/Proofs/VSIBlock.lean` (lines `1981`--`2022`) for finite integer/rational coefficient tables of the `16` $k = 4$ Ricci entries and `256` $k = 4$ Weyl entries (bridged to real tensor definitions), and in `ProjectiveLO/Proofs/Heisenberg.lean` (line `41`) for `gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1`.
- **Key imported Mathlib theorems:** `IsCompact.exists_isMaxOn`, Rolle's theorem `exists_deriv_eq_zero`, `IsCoprime`/`Polynomial.aeval`, `ContDiff`/`HasDerivAt`/`Filter.Tendsto`, and (in companion Part I) `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.hasDerivAt_arcsin`, `MvPolynomial.pderiv`, and `AddCircle`/`Quotient` `CompactSpace`/`ConnectedSpace`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

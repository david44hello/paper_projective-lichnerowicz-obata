# What to Read First

This guide explains what is proved in the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *The projective Lichnerowicz--Obata conjecture holds in every signature* (Dave Goel, Hexagon `2612.00545`, Zenodo `10.5281/zenodo.24884424`), how the repository maps to the paper, which imported Mathlib results and kernel-checked `decide` steps are used, and how the release is verified.

## 1. Palomar Registry Scope (`PALOMAR-2026-12-06-000073` v1: Section 5.1 Divided-Difference Rigidity & Explicit `r_max = 2` Curvature-Formula Blowup)

Registered live on Palomar at <https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000073&version=1> (`PALOMAR-2026-12-06-000073` v1, automated review: no problems identified). The self-contained, Mathlib-only Palomar challenge [`RegistryChallenge.lean`](RegistryChallenge.lean) (namespace `ProjectiveLORegistry`) compares strictly the **Section 5.1 arbitrary-dimension, 100%-unconditional divided-difference rigidity and explicit `r_max = 2` curvature-formula blowup theorem** against [`RegistrySolution.lean`](RegistrySolution.lean) (`74` lines), proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom Lean axioms, zero external hypotheses, zero `decide`, and no proof holes in `ProjectiveLO/` or `RegistrySolution.lean`:

- **`section_5_1_divided_difference_and_rmax2_blowup` (Section 5.1):** Levi-Civita ODE integration `F(t) = a (1 - t)^{-C} t^{1 + r + C}` on `(0, 1)`; constant equality `a_i = a_j` from bounded weighted divided differences on `OpenSimplex r`; strict exponent bounds `-2 < C < 1 - r` forcing `r = 2` and `-2 < C < -1` for `r ≥ 2` and `a ≠ 0` as consequences of both ordered scaling-ray endpoint-vanishing assumptions into `0` and `1`; the algebraic identity equating the explicit real-valued curvature formulas `diagMetricNegGaussCurv` and `rmax2CurvEig` for `ρ₁ ≠ ρ₂` and `F(ρ₁), F(ρ₂) ≠ 0` (whose geometric interpretation as Gaussian curvature uses the standard coordinate formula for a smooth nondegenerate diagonal metric); two-step Rolle trapezoid-rule remainder `F'''(ξ)/24` for `C³` profiles on `[ρ₁, ρ₂]`; and unboundedness of the explicit real-valued curvature formula `|rmax2CurvEig (lcProfile a C 2)|` on `0 < ρ₁ < ρ₂ < 1` for `a ≠ 0` and `-2 < C < -1`. (Standalone analytic/ODE core; omits manifold derivation of the local Levi-Civita chart and defined Riemannian curvature on a smooth manifold.)

## 2. Companion Full Library (`ProjectiveLO/` & `comparator/`, 14 Mapped Declarations)

In addition to the registered Section 5.1 theorem above, [`ProjectiveLO/Paper/Statements.lean`](ProjectiveLO/Paper/Statements.lean) and [`ProjectiveLO/Paper/Theorems.lean`](ProjectiveLO/Paper/Theorems.lean) (compared in [`comparator/Challenge.lean`](../comparator/Challenge.lean)) contain:

- **Six unconditional Part I geometric sharpness & all-orders VSI constructions** (outside `RegistryChallenge.lean`):
  - `theorem_1_2_sharpness` (`Proofs/Heisenberg.lean`): closed connected Heisenberg nilmanifold products $M^3 \times T^{n-3}$ across every indefinite signature $(p, q)$ with $n = p + q \ge 3$, non-Killing affine field $K$, non-flat curvature, and non-constant sectional curvature on the totally geodesic $M^3$ factor (hence on $M^3 \times T^{n-3}$).
  - `proposition_1_5_noncompact` (`Proofs/NoncompactModel.lean`): complete non-affine projective flow on $(0, 1)_\rho \times N^{n-1}$, signature $(p, q)$, Levi-Civita connection and Sinjukov equation for every constant symmetric $g_0$, warped-product curvature formulas, and finite radial geodesic length $\pi/2$.
  - `proposition_6_1_vsi_all_orders`, `proposition_6_1_smooth_base`, `proposition_6_1_nabla_lambda`, `proposition_6_1_k4_weyl` (`Proofs/VSIBlock.lean`): all-orders VSI obstruction for every $k \ge 4$, concrete $C^\infty$ realization on $\Delta \neq 0$, exact $\nabla\Lambda$ with $c_1 = 0$, and complete $k = 4$ Riemann/Ricci/$S=0$/Weyl nonvanishing.
- **Five additional unconditional analytic/algebraic cores** (outside `RegistryChallenge.lean`):
  - `lemma_2_1_canonical_reduction` (`Proofs/Section2and3.lean`), `lemma_3_1_spectral_riccati_and_bezout` (`Proofs/Section2and3.lean`), `theorem_4_2_and_4_3_single_block_max_principle` (`Proofs/Section4andProp14.lean`), `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno` (`Proofs/Section5b.lean`), and `proposition_1_4_lorentzian_surface_core` (`Proofs/Section4andProp14.lean`).
- **Part III — Two explicitly parameterized global declarations** (`Defs/GlobalModel.lean`, `Proofs/GlobalClosure.lean`):
  - `theorem_1_1_main` and `corollary_1_3_groups` assemble global Theorem 1.1 and Corollary 1.3(1)--(3) using explicit named hypothesis structures `ExternalLiterature`, `SmoothD2Bridge`, and `Corollary13Context` (zero custom Lean axioms). Inside `Proofs/GlobalClosure.lean`, `theorem_1_1_main` directly invokes all four Sections 3--5 engines (including the registered Section 5.1 engine): `lemma_3_1_spectral_riccati_and_bezout.1` (real Riccati lock), `theorem_4_2_and_4_3_single_block_max_principle.2.2.2` (compact maximum principle), `section_5_1_divided_difference_and_rmax2_blowup.2.2.1`/`.2.2.2.2.2` (divided-difference bounds & $r = 2$ blowup), and `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno.2.1` (volume-density lock $C = -1$).
  - `Proofs/PackageExample.lean` proves that the inputs `ExternalLiterature`, `SmoothD2Bridge` and `Corollary13Context` hold together for the closed Heisenberg manifold of Theorem 1.2 in signature (2, 1). The bridge input holds there because every projective field on this manifold is affine.

### Cited Theorems and the Case `D(g) = 1` in `ExternalLiterature` and `Corollary13Context` (Part III Only)

None of the following is assumed by the unconditional Section 5.1 target in `RegistryChallenge.lean` or any of the 11 companion unconditional library declarations:

| Field (`Defs/GlobalModel.lean`) | Source | Role in Part III |
|---|---|---|
| `ExternalLiterature.matveev_2012_dim2` | V. S. Matveev, *J. Math. Soc. Japan* 64(1), 2012, 107--152 (`arXiv:1002.3934`), Thm. 6 | Closed connected Lorentzian surfaces ($n = 2$) |
| `ExternalLiterature.deg_one_affine` | Benenti--Sinjukov degree $D(g) = 1$ (standard, proved in Section 2 of the paper) | Homothety rigidity when $D(g) = 1$ |
| `ExternalLiterature.kiosak_matveev_mounoud_ge3` | V. Kiosak & V. S. Matveev, *Comm. Math. Phys.* 297(2), 2010, 401--426 (`arXiv:0810.0994`); V. S. Matveev & P. Mounoud, *Ann. Global Anal. Geom.* 38(3), 2010, 259--271 (`arXiv:0909.5344`), Cor. 5.2 | Indefinite manifolds with $n \ge 3$, $D(g) \ge 3$ |
| `ExternalLiterature.matveev_mounoud_2010_gallot_tanno` | V. S. Matveev & P. Mounoud, *Ann. Global Anal. Geom.* 38(3), 2010, 259--271 (`arXiv:0909.5344`), Thm. 1 | Nonexistence of non-constant global Gallot--Tanno solutions ($B_0 \neq 0$) on closed indefinite manifolds ($n \ge 3$) |
| `ExternalLiterature.matveev_2007_definite` | V. S. Matveev, *J. Differential Geom.* 75(3), 2007, 459--502 (`arXiv:math/0407337`) | Non-round-sphere definite components (`M.IsNotRoundSphereQuotient`) in Corollary 1.3(2) |
| `Corollary13Context.kobayashi_lie_alg_to_group` | S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer, 1972, Ch. IV | Lie algebra equality $\Rightarrow \operatorname{Proj}_0(M,g) = \operatorname{Aff}_0(M,g)$ |

## 3. Scope Precisions, Imported Mathlib Machinery, and Kernel-Checked `decide`

- **Scope precisions (also in [`AUDIT_NOTES.md`](AUDIT_NOTES.md)):**
  - The registered target in `RegistryChallenge.lean` formalizes the arbitrary-dimension divided-difference rigidity (with strict exponent bounds `-2 < C < 1 - r` and `r = 2` proved for `r ≥ 2` and `a ≠ 0` under both ordered scaling-ray endpoint-vanishing assumptions into `0` and `1`) and the explicit real-valued `r_max = 2` curvature-formula identity (for `ρ₁ ≠ ρ₂`, `F(ρ₁), F(ρ₂) ≠ 0`) and unboundedness (for `a ≠ 0`, `-2 < C < -1`) of Section 5.1 unconditionally (their interpretation as Gaussian curvature uses the standard coordinate formula for a smooth nondegenerate diagonal metric; clause (4) does not impose differentiability at the nodes, and smooth pseudo-Riemannian manifold chart/curvature derivations absent from Mathlib `v4.35.0` are isolated in `SmoothD2Bridge` / `ExternalLiterature` in Part III).
  - In companion library `Defs/NoncompactModel.lean`, `warpGamma`, Sinjukov compatibility, and $\mathcal{L}_v \nabla$ are proved for every constant symmetric matrix $g_0$, and `warpSectCurvMixed` / `warpSectCurvHoriz` take the standard warped-product curvature formulas as definitions.
  - In companion library `Defs/Heisenberg.lean`, non-constant sectional curvature is established on the totally geodesic $M^3$ factor (`¬ HasConstSectCurvHeis (heisSigma p) κ`).
- **Kernel-checked `decide` disclosures (zero `native_decide` anywhere; zero `decide` in `RegistryChallenge.lean` / `RegistrySolution.lean`):**
  - `ProjectiveLO/Proofs/VSIBlock.lean` (lines `1981`--`2022`) uses kernel-checked `decide` on finite integer/rational coefficient tables for $k = 4$ Ricci (`16` entries) and Weyl (`256` entries), algebraically bridged to the real tensor definitions.
  - `ProjectiveLO/Proofs/Heisenberg.lean` (line `41`) uses kernel-checked `decide` for the single group commutator identity `gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1` in `Heis3Z`.
  - `ProjectiveLO/Proofs/PackageExample.lean` and line `2180` of `ProjectiveLO/Proofs/VSIBlock.lean` use kernel-checked `decide` for small numerical facts.
- **Key imported Mathlib results:**
  - `IsCompact.exists_isMaxOn` (compact-level-set maximum principle in `Proofs/Section4andProp14.lean`);
  - `exists_deriv_eq_zero` (Rolle's theorem for two-step trapezoid remainder $F'''(\xi)/24$ in `Proofs/Section5a.lean`);
  - `IsCoprime` / `Polynomial.aeval` (Bézout real-eigenvector vanishing and single-block polynomial evaluation in `Proofs/Section2and3.lean` and `Proofs/Section4andProp14.lean`);
  - `ContDiff` / `HasDerivAt` / `Filter.Tendsto` calculus and asymptotics API across Sections 3--5;
  - `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.hasDerivAt_arcsin`, `MvPolynomial.pderiv`, and `AddCircle` / `Quotient` `CompactSpace`/`ConnectedSpace` in the companion Part I library proofs.

## 4. Code Layout & Verification

- **Definitions (`ProjectiveLO/Defs/`):** `Heisenberg.lean`, `NoncompactModel.lean`, `VSIBlock.lean`, `CoreEngines.lean`, `GlobalModel.lean`.
- **Statements & Theorems (`ProjectiveLO/Paper/`):** `Statements.lean`, `Theorems.lean`.
- **Proofs (`ProjectiveLO/Proofs/`):** `Heisenberg.lean`, `NoncompactModel.lean`, `VSIBlock.lean`, `Section2and3.lean`, `Section4andProp14.lean`, `Section5a.lean`, `Section5b.lean`, `Section5.lean`, `GlobalClosure.lean`, `PackageExample.lean`.
- **Maps & Audit Files:** [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv), [`AUDIT.md`](AUDIT.md), [`AUDIT_NOTES.md`](AUDIT_NOTES.md).
- **Verification suite:**
  - `bash scripts/check.sh` scans all Lean sources for forbidden constructs, builds both `ProjectiveLO` and `RegistrySolution` (`lake --no-cache build`, from empty in a fresh checkout), runs `#print axioms` on all 14 mapped declarations, and checks `AUDIT.md` byte-for-byte.
  - `bash scripts/kernel_replay.sh` replays all `.olean` modules of `ProjectiveLO` via `leanchecker`, exports via `leanexport`, and checks the export with all six configured checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`). `RegistrySolution` is replayed with `lake env leanchecker RegistrySolution`.
  - `lake comparator` compares both `lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean` (1 unconditional Section 5.1 Registry target, `lean/comparator.json`) and `comparator/Challenge.lean` vs `ProjectiveLO` (all 14 library targets, `comparator/comparator.json`) in Standard, 6-kernel `--paranoid`, and external `nanoda 0.4.32` modes, plus a mutated-definition negative control (`exit 1`). See [`comparator/README.md`](../comparator/README.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

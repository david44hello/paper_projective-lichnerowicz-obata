# What to Read First

This guide explains what is proved in the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *The projective Lichnerowicz--Obata conjecture holds in every signature* (Dave Goel, Hexagon `2612.00545`, Zenodo `10.5281/zenodo.24884424`), how the repository maps to the paper, which imported Mathlib results and kernel-checked `decide` steps are used, and how the release is verified.

## 1. Palomar Registry Scope (4 Unconditional Sections 3--5 Core Obstructions)

The self-contained, Mathlib-only Palomar challenge [`RegistryChallenge.lean`](RegistryChallenge.lean) (`312` lines / `15.8` KiB, namespace `ProjectiveLORegistry`) compares strictly the **4 arbitrary-dimension, 100%-unconditional core analytic, spectral, algebraic, and geometric obstructions of Sections 3--5** against [`RegistrySolution.lean`](RegistrySolution.lean) (`267` lines), all proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom Lean axioms, zero external hypotheses, zero `decide`, and zero `sorry` in `ProjectiveLO/` or `RegistrySolution.lean`:

1. **`lemma_3_1_spectral_riccati_and_bezout` (Lemma 3.1):** global bounded Riccati ODE lock (`ρ' = Q(ρ)` with non-constant bounded real solution forces `Q(t) = t(1 - t)` and `ρ(t) ∈ [0, 1]` for all `t ∈ ℝ`); complex `z² + 1` orbit from any `ρ₀` with `Im ρ₀ > 0, ρ₀ ≠ i` attaining `Im > 1`; matrix trace-projector identity `tr(DP · A) = 0` for `P² = P`, `PA = AP`, `DP = P·DP + DP·P`; and Bézout vanishing of real generalized eigenvectors for non-real eigenvalues (`Im λ ≠ 0`). (Standalone ODE/matrix/algebraic core; omits the manifold Riesz contour integral and compactness maximizer on $M$.)
2. **`theorem_4_2_and_4_3_single_block_max_principle` (Theorems 4.2 & 4.3):** exact Bolsinov--Matveev single-block polynomial invariant evaluation `h₁(χ_rem((ρ₀ + c)I + N₁) w, N₁^{k-1} w) = ε · χ_rem(ρ₀ + c) · w_{k-1}² · Δ²` for arbitrary block size `k ≥ 2`, arbitrary real polynomial `χ_rem ∈ ℝ[X]`, and arbitrary tangent vector `w`; realness and conjugate-pair positivity `|μ₀ - μ|² > 0` of `χ_rem(μ₀)`; and the abstract compact-space maximum-principle contradiction eliminating every `k₁ ≥ 2` Jordan block. (Standalone coordinate/compact-space core; omits manifold derivation of the local Bolsinov--Matveev chart.)
3. **`section_5_1_divided_difference_and_rmax2_blowup` (Section 5.1):** Levi-Civita ODE integration `F(t) = a (1 - t)^{-C} t^{1 + r + C}` on `(0, 1)`; constant equality `a_i = a_j` from bounded weighted divided differences on `OpenSimplex r`; divided-difference exponent bounds `-2 < C < 1 - r` forcing `r = 2` and `-2 < C < -1`; exact `r = 2` diagonal Gaussian curvature identity matching `rmax2CurvEig`; two-step Rolle trapezoid-rule remainder `F'''(ξ)/24`; and unboundedness of `|rmax2CurvEig (lcProfile a C 2)|` on `0 < ρ₁ < ρ₂ < 1`. (Standalone analytic/ODE core; omits manifold derivation of the local Levi-Civita chart.)
4. **`section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno` (Section 5.2):** `r_max = 1` volume-density `C = -1` lock; canonical Jordan-block bivector commutator `[e₁ ∧ e₂, N] = -2 ε N^{k-1} ≠ 0` and `[e₁ ∧ e₂, N^m] = 0` (`m ≥ 2`) for every `k ≥ 2` and `ε ∈ {±1}` together with polynomial centralizer quotient reduction `[RX - P'(c₀) X, c₀ I + N] = 0`; global Möbius-flow divergence of curvature-operator quotient eigenvalues `|f'(0)(h_t(x))|` and `|f'(1)(h_t(x))|`; clopen trace-denominator identities; and the Gallot--Tanno algebraic identity. (Standalone algebraic/ODE core; omits smooth-manifold curvature-operator reduction to the local chart and the cited Matveev--Mounoud 2010 global Gallot--Tanno theorem.)

## 2. Companion Full Library (`ProjectiveLO/` & `comparator/`, 14 Mapped Declarations)

In addition to the 4 registered Sections 3--5 core obstructions above, [`ProjectiveLO/Paper/Statements.lean`](ProjectiveLO/Paper/Statements.lean) and [`ProjectiveLO/Paper/Theorems.lean`](ProjectiveLO/Paper/Theorems.lean) (compared in [`comparator/Challenge.lean`](../comparator/Challenge.lean)) contain:

- **Six unconditional Part I geometric sharpness & all-orders VSI constructions** (outside `RegistryChallenge.lean`):
  - `theorem_1_2_sharpness` (`Proofs/Heisenberg.lean`): closed connected Heisenberg nilmanifold products $M^3 \times T^{n-3}$ across every indefinite signature $(p, q)$ with $n = p + q \ge 3$, non-Killing affine field $K$, non-flat curvature, and non-constant sectional curvature on the totally geodesic $M^3$ factor (hence on $M^3 \times T^{n-3}$).
  - `proposition_1_5_noncompact` (`Proofs/NoncompactModel.lean`): complete non-affine projective flow on $(0, 1)_\rho \times N^{n-1}$, signature $(p, q)$, Levi-Civita connection and Sinjukov equation for every constant symmetric $g_0$, warped-product curvature formulas, and finite radial geodesic length $\pi/2$.
  - `proposition_6_1_vsi_all_orders`, `proposition_6_1_smooth_base`, `proposition_6_1_nabla_lambda`, `proposition_6_1_k4_weyl` (`Proofs/VSIBlock.lean`): all-orders VSI obstruction for every $k \ge 4$, concrete $C^\infty$ realization on $\Delta \neq 0$, exact $\nabla\Lambda$ with $c_1 = 0$, and complete $k = 4$ Riemann/Ricci/$S=0$/Weyl nonvanishing.
- **Two additional unconditional algebraic cores** (outside `RegistryChallenge.lean`):
  - `lemma_2_1_canonical_reduction` (`Proofs/Section2and3.lean`): trace elimination and quadratic square completion assuming $\beta \neq 0$.
  - `proposition_1_4_lorentzian_surface_core` (`Proofs/Section4andProp14.lean`): 2D null-basis commutator, 3-case trichotomy, flat-torus periodicity, linear-growth contradiction, rank-1 exactness, and Koszul symmetry-swap vanishing.
- **Part III — Two explicitly parameterized global declarations** (`Defs/GlobalModel.lean`, `Proofs/GlobalClosure.lean`):
  - `theorem_1_1_main` and `corollary_1_3_groups` assemble global Theorem 1.1 and Corollary 1.3(1)--(3) using explicit named hypothesis structures `ExternalLiterature`, `SmoothD2Bridge`, and `Corollary13Context` (zero custom Lean axioms). Inside `Proofs/GlobalClosure.lean`, `theorem_1_1_main` directly invokes all four registered Sections 3--5 engines: `lemma_3_1_spectral_riccati_and_bezout.1` (real Riccati lock), `theorem_4_2_and_4_3_single_block_max_principle.2.2.2` (compact maximum principle), `section_5_1_divided_difference_and_rmax2_blowup.2.2.1`/`.2.2.2.2.2` (divided-difference bounds & $r = 2$ blowup), and `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno.2.1` (volume-density lock $C = -1$).

### Cited Published Theorems Isolated in `ExternalLiterature` and `Corollary13Context` (Part III Only)

None of the following is assumed by any of the 4 unconditional targets in `RegistryChallenge.lean` or any of the 8 companion unconditional library declarations:

| Field (`Defs/GlobalModel.lean`) | Published Refereed Source | Role in Part III |
|---|---|---|
| `ExternalLiterature.matveev_2012_dim2` | V. S. Matveev, *J. Math. Soc. Japan* 64(1), 2012, 107--152 (`arXiv:1002.3934`), Thm. 6 | Closed connected Lorentzian surfaces ($n = 2$) |
| `ExternalLiterature.deg_one_affine` | Benenti--Sinjukov degree $D(g) = 1$ (standard / classical) | Homothety rigidity when $D(g) = 1$ |
| `ExternalLiterature.kiosak_matveev_mounoud_ge3` | V. Kiosak & V. S. Matveev, *Comm. Math. Phys.* 297(2), 2010, 401--426 (`arXiv:0810.0994`); V. S. Matveev & P. Mounoud, *Ann. Global Anal. Geom.* 38(3), 2010, 259--271 (`arXiv:0909.5344`), Cor. 5.2 | Indefinite manifolds with $n \ge 3$, $D(g) \ge 3$ |
| `ExternalLiterature.matveev_mounoud_2010_gallot_tanno` | V. S. Matveev & P. Mounoud, *Ann. Global Anal. Geom.* 38(3), 2010, 259--271 (`arXiv:0909.5344`), Thm. 1 | Nonexistence of non-constant global Gallot--Tanno solutions ($B_0 \neq 0$) on closed indefinite manifolds ($n \ge 3$) |
| `ExternalLiterature.matveev_2007_definite` | V. S. Matveev, *J. Differential Geom.* 75(3), 2007, 459--502 (`arXiv:math/0407337`) | Non-round-sphere definite components (`M.IsNotRoundSphereQuotient`) in Corollary 1.3(2) |
| `Corollary13Context.kobayashi_lie_alg_to_group` | S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer, 1972, Ch. IV | Lie algebra equality $\Rightarrow \operatorname{Proj}_0(M,g) = \operatorname{Aff}_0(M,g)$ |

## 3. Scope Precisions, Imported Mathlib Machinery, and Kernel-Checked `decide`

- **Scope precisions (also in [`AUDIT_NOTES.md`](AUDIT_NOTES.md)):**
  - The 4 registered targets in `RegistryChallenge.lean` formalize the arbitrary-dimension analytic, spectral, ODE, algebraic, maximum-principle, divided-difference, commutator, and curvature-blowup obstructions of Sections 3--5 unconditionally, omitting smooth pseudo-Riemannian manifold chart/bundle derivations absent from Mathlib `v4.35.0` (isolated in `SmoothD2Bridge` / `ExternalLiterature` in Part III).
  - In companion library `Defs/NoncompactModel.lean`, `warpGamma`, Sinjukov compatibility, and $\mathcal{L}_v \nabla$ are proved for every constant symmetric matrix $g_0$, and `warpSectCurvMixed` / `warpSectCurvHoriz` take the standard warped-product curvature formulas as definitions.
  - In companion library `Defs/Heisenberg.lean`, non-constant sectional curvature is established on the totally geodesic $M^3$ factor (`¬ HasConstSectCurvHeis (heisSigma p) κ`).
- **Kernel-checked `decide` disclosures (zero `native_decide` anywhere; zero `decide` in `RegistryChallenge.lean` / `RegistrySolution.lean`):**
  - `ProjectiveLO/Proofs/VSIBlock.lean` (lines `1981`--`2022`) uses kernel-checked `decide` on finite integer/rational coefficient tables for $k = 4$ Ricci (`16` entries) and Weyl (`256` entries), algebraically bridged to the real tensor definitions.
  - `ProjectiveLO/Proofs/Heisenberg.lean` (line `41`) uses kernel-checked `decide` for the single group commutator identity `gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1` in `Heis3Z`.
- **Key imported Mathlib results:**
  - `IsCompact.exists_isMaxOn` (compact-level-set maximum principle in `Proofs/Section4andProp14.lean`);
  - `exists_deriv_eq_zero` (Rolle's theorem for two-step trapezoid remainder $F'''(\xi)/24$ in `Proofs/Section5a.lean`);
  - `IsCoprime` / `Polynomial.aeval` (Bézout real-eigenvector vanishing and single-block polynomial evaluation in `Proofs/Section2and3.lean` and `Proofs/Section4andProp14.lean`);
  - `ContDiff` / `HasDerivAt` / `Filter.Tendsto` calculus and asymptotics API across Sections 3--5;
  - `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.hasDerivAt_arcsin`, `MvPolynomial.pderiv`, and `AddCircle` / `Quotient` `CompactSpace`/`ConnectedSpace` in the companion Part I library proofs.

## 4. Code Layout & Verification

- **Definitions (`ProjectiveLO/Defs/`):** `Heisenberg.lean`, `NoncompactModel.lean`, `VSIBlock.lean`, `CoreEngines.lean`, `GlobalModel.lean`.
- **Statements & Theorems (`ProjectiveLO/Paper/`):** `Statements.lean`, `Theorems.lean`.
- **Proofs (`ProjectiveLO/Proofs/`):** `Heisenberg.lean`, `NoncompactModel.lean`, `VSIBlock.lean`, `Section2and3.lean`, `Section4andProp14.lean`, `Section5a.lean`, `Section5b.lean`, `Section5.lean`, `GlobalClosure.lean`.
- **Maps & Audit Files:** [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv), [`AUDIT.md`](AUDIT.md), [`AUDIT_NOTES.md`](AUDIT_NOTES.md).
- **Verification suite:**
  - `bash scripts/check.sh` scans all Lean sources for forbidden constructs, builds both `ProjectiveLO` and `RegistrySolution` from empty (`lake --no-cache build`), runs `#print axioms` on all 14 mapped declarations, and checks `AUDIT.md` byte-for-byte.
  - `bash scripts/kernel_replay.sh` replays all `.olean` library modules plus `RegistrySolution` via `leanchecker`, exports via `leanexport`, and checks the export with all six configured checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`), supplemented by standalone `nanoda 0.4.32`.
  - `lake comparator` compares both `lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean` (4 unconditional Sections 3--5 Registry targets, `lean/comparator.json`) and `comparator/Challenge.lean` vs `ProjectiveLO` (all 14 library targets, `comparator/comparator.json`) in Standard, 6-kernel `--paranoid`, and external `nanoda 0.4.32` modes, plus a mutated-definition negative control (`exit 1`). See [`comparator/README.md`](../comparator/README.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

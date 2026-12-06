# What to Read First

This guide explains what is proved in the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *The projective Lichnerowicz--Obata conjecture holds in every signature* (Dave Goel, Hexagon `2612.00545`, Zenodo `10.5281/zenodo.24884424`), how the repository maps to the paper, which imported Mathlib results and kernel-checked `decide` steps are used, and how the release is verified.

## 1. Palomar Registry Scope (6 Unconditional Part I Theorems)

The self-contained, Mathlib-only Palomar challenge [`RegistryChallenge.lean`](RegistryChallenge.lean) (`530` lines / `26.4` KiB, namespace `ProjectiveLORegistry`) compares strictly the **6 complete geometric and differential-algebraic Part I theorems** against [`RegistrySolution.lean`](RegistrySolution.lean) (`665` lines), all proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom Lean axioms, zero external hypotheses, and zero `sorry` in `ProjectiveLO/` or `RegistrySolution.lean`:

1. **`theorem_1_2_sharpness` (Theorem 1.2):** `Heis_3(ℤ)` group commutator and free, properly discontinuous, cocompact deck action; compact connected quotient $M^3 \times T^{n-3}$ (`HeisTorus`); explicit invertible Sylvester congruence to `signatureDiag p q` for all indefinite signatures $(p, q)$ with $n = p + q \ge 3$; unique Koszul Levi-Civita connection `heisGamma`; globally smooth non-Killing affine field $K$ (`lieDerivK_g3 = 2 dz² ≠ 0`, `covDeriv_lieK_g3 = 0`, `lieDerivK_nabla = 0`); non-flat curvature $R(e_3, e_2)e_2 = -L L'' e_1 = 12\pi^2 e_1 \neq 0$ at $z = 0$; and non-constant sectional curvature `∀ κ, ¬ HasConstSectCurvHeis (heisSigma p) κ` on the totally geodesic $M^3$ factor, which immediately rules out constant sectional curvature on the full product $M^3 \times T^{n-3}$ for every $n \ge 3$.
2. **`proposition_1_5_noncompact` (Proposition 1.5 & Section 7):** complete non-affine projective flow $\Phi_t$ on $(0, 1)_\rho \times N^{n-1}$; explicit signature $(p, q)$ congruence; Levi-Civita connection `warpGamma`, Sinjukov equation, $\mathcal{L}_v g$, and projective non-affine $\mathcal{L}_v \nabla$ for every constant symmetric base matrix $g_0$; warped-product sectional curvature formulas for $n \ge 3$ and $n = 2$; and exact finite radial geodesic length $\int_\varepsilon^{1-\varepsilon} \text{radialArcIntegrand} = \arcsin(1 - 2\varepsilon) \to \pi/2$.
3. **`proposition_6_1_vsi_all_orders` (Proposition 6.1(1)):** exact differential-algebraic frame `[e_a, e_b]`, Koszul Levi-Civita connection `vsiGamma`, weighted coordinate-degree induction on recursive covariant curvature derivatives $\nabla^m R$ for all $k \ge 4$ and $m \ge 0$, vanishing of every complete metric contraction containing $N$ or $\nabla^m R$, strict nilpotency $\operatorname{tr}(\mathcal{R}^r) = 0$ ($r \ge 1$), and $\mathcal{R}^{2k} = 0$.
4. **`proposition_6_1_smooth_base` (Proposition 6.1(1)–(2) $C^\infty$ realization):** concrete smooth-function realization of `DiffBase k R` on $\Omega_F = \{(\rho, y) \mid F(\rho) + (k-1)y \neq 0\}$ for every $k \ge 4$ and every `ContDiff ℝ ∞ F`, binding `dRho` and `dY` to actual `HasDerivAt` partial derivatives.
5. **`proposition_6_1_nabla_lambda` (Proposition 6.1(2)):** exact formula $\nabla\Lambda = -\frac{k(k-2)}{4\Delta^2} N^{k-2} - \frac{k e_k(\Delta)}{2\Delta^2} N^{k-1}$ and uniqueness of vanishing linear coefficient $c_1 = 0$ in any expansion $\sum c_m N^m$ for all $k \ge 4$.
6. **`proposition_6_1_k4_weyl` (Proposition 6.1(3)):** exact $k = 4$ Riemann curvature, complete 16-component Ricci tensor, scalar curvature $S = 0$, complete 256-component trace-free Weyl tensor ($W_{2424} = 2 W_{1434} = 2 W_{2334} = 2\Psi/\Delta^3$, universal vanishing outside the 3 symmetry orbits), and nonvanishing of $W_{2424}$ on every nonempty open subset of $\{\Delta \neq 0\}$.

## 2. Companion Full Library (`ProjectiveLO/` & `comparator/`, 14 Mapped Declarations)

In addition to Part I, [`ProjectiveLO/Paper/Statements.lean`](ProjectiveLO/Paper/Statements.lean) and [`ProjectiveLO/Paper/Theorems.lean`](ProjectiveLO/Paper/Theorems.lean) (compared in [`comparator/Challenge.lean`](../comparator/Challenge.lean)) contain:

- **Part II — Six standalone unconditional core analytic/algebraic engines** (excluded from `RegistryChallenge.lean` because they isolate algebraic/ODE/matrix cores rather than full manifold statements):
  - `lemma_2_1_canonical_reduction` (`Proofs/Section2and3.lean`): trace elimination and quadratic square completion assuming $\beta \neq 0$ (does not prove manifold non-constant spectrum or $\beta \neq 0$).
  - `lemma_3_1_spectral_riccati_and_bezout` (`Proofs/Section2and3.lean`): real/complex Riccati ODE blowup/lock, matrix trace-projector identity $\operatorname{tr}(DP \cdot A) = 0$, and Bézout real-eigenvector vanishing (omits manifold Riesz contour integral and compactness maximizer).
  - `theorem_4_2_and_4_3_single_block_max_principle` (`Proofs/Section4andProp14.lean`): single-block evaluation $h_1(\chi_{\mathrm{rem}}(L_1) w, N_1^{k-1} w) = \varepsilon \chi_{\mathrm{rem}}(\rho_0 + c) w_{k-1}^2 \Delta^2$, real/conjugate-pair positivity, and abstract compact maximum-principle contradiction.
  - `section_5_1_divided_difference_and_rmax2_blowup` (`Proofs/Section5a.lean`): Levi-Civita ODE integration, constant equality $a_i = a_j$, divided-difference exponent bounds $-2 < C < 1 - r$ forcing $r = 2$, exact $r = 2$ Gaussian curvature, trapezoid remainder $F'''(\xi)/24$ via two-step Rolle, and curvature blowup for $-2 < C < -1$.
  - `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno` (`Proofs/Section5b.lean`): volume-density $C = -1$ lock, canonical Jordan-block commutator $[e_1 \wedge e_2, N] = -2\varepsilon N^{k-1}$ and $[X, N^m] = 0$ ($m \ge 2$), Ricci centralizer quotient eigenvalue, Möbius flow divergence, clopen trace denominators, and Gallot--Tanno algebraic identity.
  - `proposition_1_4_lorentzian_surface_core` (`Proofs/Section4andProp14.lean`): 2D null-basis commutator, 3-case trichotomy, flat-torus periodicity, linear-growth contradiction, rank-1 exactness, and Koszul symmetry-swap vanishing.
- **Part III — Two explicitly parameterized global declarations** (`Defs/GlobalModel.lean`, `Proofs/GlobalClosure.lean`):
  - `theorem_1_1_main` and `corollary_1_3_groups` assemble global Theorem 1.1 and Corollary 1.3(1)--(3) using explicit named hypothesis structures `ExternalLiterature`, `SmoothD2Bridge`, and `Corollary13Context` (zero custom Lean axioms). Inside `Proofs/GlobalClosure.lean`, `theorem_1_1_main` directly invokes four Part II engine results: `lemma_3_1_spectral_riccati_and_bezout.1` (real Riccati lock), `theorem_4_2_and_4_3_single_block_max_principle.2.2.2` (compact maximum principle), `section_5_1_divided_difference_and_rmax2_blowup.2.2.1`/`.2.2.2.2.2` (divided-difference bounds & $r = 2$ blowup), and `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno.2.1` (volume-density lock $C = -1$).

### Cited Published Theorems Isolated in `ExternalLiterature` and `Corollary13Context` (Part III Only)

None of the following is assumed by any of the 6 unconditional targets in `RegistryChallenge.lean` or the 6 unconditional Part II engines:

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
  - In `Defs/NoncompactModel.lean`, `warpGamma`, Sinjukov compatibility, and $\mathcal{L}_v \nabla$ are proved for every constant symmetric matrix $g_0$ (flat base / normal coordinates at a point), and `warpSectCurvMixed` / `warpSectCurvHoriz` take the standard warped-product curvature formulas ($-f''/f$ and $(K_{g_0} - \cos^2 t)/\sin^2 t$) as definitions (mirroring the paper's citation of standard warped-product formulas).
  - In `Defs/Heisenberg.lean`, non-constant sectional curvature is established on the totally geodesic $M^3$ factor (`¬ HasConstSectCurvHeis (heisSigma p) κ`), which directly rules out constant sectional curvature on $M^3 \times T^{n-3}$ for all $n \ge 3$.
- **Kernel-checked `decide` disclosures (zero `native_decide` anywhere):**
  - `ProjectiveLO/Proofs/VSIBlock.lean` (lines `1981`--`2022`) proves the complete $k = 4$ Ricci (`16` entries) and Weyl (`256` entries) vanishing and exact coefficient identities via kernel-checked `decide` over finite integer/rational coefficient tables (`k4RicciC2/C3`, `k4Weyl2C2/C3`), algebraically bridged to the real tensor definitions `k4Riemann`, `k4Ricci`, `k4Scalar`, and `k4Weyl`.
  - `ProjectiveLO/Proofs/Heisenberg.lean` (line `41`) and `RegistrySolution.lean` use kernel-checked `decide` for the single group commutator identity `gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1` in `Heis3Z`.
- **Key imported Mathlib results:**
  - `intervalIntegral.integral_eq_sub_of_hasDerivAt` and `Real.hasDerivAt_arcsin` (radial geodesic length $\pi/2$ in `Proofs/NoncompactModel.lean`);
  - `MvPolynomial.pderiv` and multivariate polynomial graded degree API (differential-algebraic frame & recursive $\nabla^m R$ degree induction in `Defs/VSIBlock.lean` and `Proofs/VSIBlock.lean`);
  - `AddCircle` / `Quotient` compactness and connectedness (`CompactSpace`, `ConnectedSpace`) in `Proofs/Heisenberg.lean`;
  - `IsCompact.exists_isMaxOn` (compact-level-set maximum principle in `Proofs/Section4andProp14.lean`);
  - `exists_deriv_eq_zero` (Rolle's theorem for two-step trapezoid remainder $F'''(\xi)/24$ in `Proofs/Section5a.lean`);
  - `IsCoprime` / `Polynomial.aeval` (Bézout real-eigenvector vanishing and single-block polynomial evaluation in `Proofs/Section2and3.lean` and `Proofs/Section4andProp14.lean`);
  - `ContDiff` / `HasDerivAt` / `Filter.Tendsto` calculus and asymptotics API across Parts I and II.

## 4. Code Layout & Verification

- **Definitions (`ProjectiveLO/Defs/`):** `Heisenberg.lean`, `NoncompactModel.lean`, `VSIBlock.lean`, `CoreEngines.lean`, `GlobalModel.lean`.
- **Statements & Theorems (`ProjectiveLO/Paper/`):** `Statements.lean`, `Theorems.lean`.
- **Proofs (`ProjectiveLO/Proofs/`):** `Heisenberg.lean`, `NoncompactModel.lean`, `VSIBlock.lean`, `Section2and3.lean`, `Section4andProp14.lean`, `Section5a.lean`, `Section5b.lean`, `Section5.lean`, `GlobalClosure.lean`.
- **Maps & Audit Files:** [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv), [`AUDIT.md`](AUDIT.md), [`AUDIT_NOTES.md`](AUDIT_NOTES.md).
- **Verification suite:**
  - `bash scripts/check.sh` scans all Lean sources for forbidden constructs, builds both `ProjectiveLO` and `RegistrySolution` from empty (`lake --no-cache build`), runs `#print axioms` on all 14 mapped declarations, and checks `AUDIT.md` byte-for-byte.
  - `bash scripts/kernel_replay.sh` replays all `.olean` library modules plus `RegistrySolution` via `leanchecker`, exports via `leanexport`, and checks the export with all six configured checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`), supplemented by standalone `nanoda 0.4.32`.
  - `lake comparator` compares both `lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean` (6 unconditional Part I Registry targets, `lean/comparator.json`) and `comparator/Challenge.lean` vs `ProjectiveLO` (all 14 library targets, `comparator/comparator.json`) in Standard, 6-kernel `--paranoid`, and external `nanoda 0.4.32` modes, plus a mutated-definition negative control (`exit 1`). See [`comparator/README.md`](../comparator/README.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

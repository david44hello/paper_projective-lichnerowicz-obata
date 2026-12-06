-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Palomar Registry Challenge — Divided-Difference Rigidity & Curvature-Formula Blowup (Section 5.1)

Self-contained Mathlib-only challenge for the arbitrary-dimension, 100%-unconditional
divided-difference rigidity and `r_max = 2` explicit curvature-formula blowup theorem of
Section 5.1 of *The projective Lichnerowicz--Obata conjecture holds in every signature*
(Dave Goel):

- `section_5_1_divided_difference_and_rmax2_blowup` (Section 5.1):
  1. Levi-Civita ODE integration: for every `r`, `C`, and nonvanishing `F` satisfying the ODE on
     `(0, 1)`, there exists `a ≠ 0` with `F(t) = a (1 - t)^{-C} t^{1 + r + C}` on `(0, 1)`;
  2. Constant equality `aᵢ = aⱼ` for all `i, j` from a uniform bound on weighted divided
     differences `|divDiffSum (fun i => lcProfile (a i) C r) ρ| ≤ B` over `U_r`;
  3. For every `r ≥ 2` and `a ≠ 0`, strict exponent bounds `-2 < C < 1 - r` forcing `r = 2` and
     `-2 < C < -1`, as consequences of the hypothesis that `uniformDivDiff (lcProfile a C r)`
     tends to zero along every ordered scaling ray into `0⁺` and into `1⁻`;
  4. For every `F` and `ρ₁ ≠ ρ₂` with `F ρ₁ ≠ 0` and `F ρ₂ ≠ 0`, the algebraic identity equating
     the explicit real-valued curvature formulas `diagMetricNegGaussCurv` and `rmax2CurvEig`
     (whose geometric interpretation as Gaussian curvature `-K_h` uses the standard coordinate
     formula for a smooth nondegenerate metric);
  5. Two-step Rolle trapezoid-rule remainder `rmax2CurvEig F ρ₁ ρ₂ = F'''(ξ) / 24` for `ρ₁ < ρ₂`
     and `F` that is `C³` on `[ρ₁, ρ₂]`;
  6. For every `a ≠ 0` and `-2 < C < -1`, unboundedness of the explicit curvature formula
     `|rmax2CurvEig (lcProfile a C 2) ρ₁ ρ₂|` on `0 < ρ₁ < ρ₂ < 1`.
-/

@[expose] public section

namespace ProjectiveLORegistry

/-! ### Levi-Civita Normal Form, Divided Differences & `r_max = 2` Curvature Definitions (Section 5.1) -/

/-- The open simplex `U_r = {0 < ρ₁ < ... < ρ_r < 1}`. -/
def OpenSimplex (r : ℕ) : Set (Fin r → ℝ) :=
  {ρ | (∀ i : Fin r, 0 < ρ i ∧ ρ i < 1) ∧ StrictMono ρ}

/-- Vandermonde denominator `Π_i(ρ) = ∏_{j ≠ i} (ρ_i - ρ_j)`. -/
def piProd {r : ℕ} (ρ : Fin r → ℝ) (i : Fin r) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (ρ i - ρ j)

/-- Weighted divided-difference sum `f(ρ) = ∑_i F_i(ρ_i) / Π_i(ρ)`. -/
noncomputable def divDiffSum {r : ℕ} (F : Fin r → ℝ → ℝ) (ρ : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, F i (ρ i) / piProd ρ i

/-- Uniform-function divided-difference sum `F[ρ₁, ..., ρ_r] = ∑_i F(ρ_i) / Π_i(ρ)`. -/
noncomputable def uniformDivDiff {r : ℕ} (F : ℝ → ℝ) (ρ : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, F (ρ i) / piProd ρ i

/-- Integrated Levi-Civita profile `F(t) = a (1 - t)^{-C} t^{1 + r + C}` on `(0, 1)`. -/
noncomputable def lcProfile (a C : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  a * (1 - t) ^ (-C) * t ^ ((1 + (r : ℝ)) + C)

/-- Explicit real-valued trapezoid-rule curvature formula (evaluating `-K_h` for a smooth
nondegenerate orthogonal metric `h = ((ρ₁ - ρ₂)/F(ρ₁)) dρ₁² - ((ρ₁ - ρ₂)/F(ρ₂)) dρ₂²`). -/
noncomputable def rmax2CurvEig (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (1 / (2 * (ρ₁ - ρ₂) ^ 3)) *
    (((ρ₁ - ρ₂) / 2) * (deriv F ρ₁ + deriv F ρ₂) - (F ρ₁ - F ρ₂))

/-- Explicit real-valued curvature formula `-((E₁ G₁ + E₂²)/(4 E² G) + (G₁² + E₂ G₂)/(4 E G²))`
(evaluating `-K_h` for a smooth nondegenerate diagonal metric `E dρ₁² + G dρ₂²` with
`E₂₂ = G₁₁ = 0`). -/
noncomputable def diagMetricNegGaussCurv (E G E₁ E₂ G₁ G₂ : ℝ) : ℝ :=
  -(E₁ * G₁ + E₂ ^ 2) / (4 * E ^ 2 * G) - (G₁ ^ 2 + E₂ * G₂) / (4 * E * G ^ 2)

/-! ### Target Theorem (Section 5.1 Divided-Difference Rigidity & Curvature-Formula Blowup) -/

/-- **Section 5.1** (Levi-Civita ODE integration for nonvanishing `F` on `(0, 1)`, constant
equality `a₁ = ... = a_r` from simplex-bounded weighted divided differences, strict exponent
bounds `-2 < C < 1 - r` and `r = 2` for `r ≥ 2` and `a ≠ 0` under ordered scaling-ray
endpoint-vanishing hypotheses at `0` and `1`, explicit real-valued `r = 2` curvature-formula
identity for `ρ₁ ≠ ρ₂` and `F ρ₁, F ρ₂ ≠ 0`, two-step Rolle remainder `F'''(ξ)/24` for `C³`
`F` on `[ρ₁, ρ₂]`, and unboundedness of the explicit curvature formula on `U₂` for `a ≠ 0`,
`-2 < C < -1`). -/
theorem section_5_1_divided_difference_and_rmax2_blowup :
  (∀ (r : ℕ) (C : ℝ) (F : ℝ → ℝ),
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, F t ≠ 0 ∧
      HasDerivAt F (F t * (((1 + (r : ℝ) + C) / t) + C / (1 - t))) t) →
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t = lcProfile a C r t) ∧
  (∀ (r : ℕ) (C : ℝ) (a : Fin r → ℝ),
    (∃ B : ℝ, ∀ ρ ∈ OpenSimplex r, |divDiffSum (fun i => lcProfile (a i) C r) ρ| ≤ B) →
    ∀ i j : Fin r, a i = a j) ∧
  (∀ (r : ℕ) (a C : ℝ), 2 ≤ r → a ≠ 0 →
    (∀ c : Fin r → ℝ, (∀ i, 0 < c i) → StrictMono c →
      Filter.Tendsto
        (fun ε : ℝ => uniformDivDiff (lcProfile a C r) (fun i => ε * c i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
    (∀ c : Fin r → ℝ, (∀ i, 0 < c i) → StrictMono c →
      Filter.Tendsto
        (fun ε : ℝ => uniformDivDiff (lcProfile a C r) (fun i => 1 - ε * c (Fin.rev i)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
    -2 < C ∧ C < 1 - (r : ℝ) ∧ r = 2) ∧
  (∀ (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ), ρ₁ ≠ ρ₂ → F ρ₁ ≠ 0 → F ρ₂ ≠ 0 →
    let E := (ρ₁ - ρ₂) / F ρ₁
    let G := -(ρ₁ - ρ₂) / F ρ₂
    let E₁ := (F ρ₁ - (ρ₁ - ρ₂) * deriv F ρ₁) / (F ρ₁) ^ 2
    let E₂ := -1 / F ρ₁
    let G₁ := -1 / F ρ₂
    let G₂ := (F ρ₂ + (ρ₁ - ρ₂) * deriv F ρ₂) / (F ρ₂) ^ 2
    diagMetricNegGaussCurv E G E₁ E₂ G₁ G₂ = rmax2CurvEig F ρ₁ ρ₂) ∧
  (∀ (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ), ρ₁ < ρ₂ → (∀ t ∈ Set.Icc ρ₁ ρ₂, ContDiffAt ℝ 3 F t) →
    ∃ ξ ∈ Set.Ioo ρ₁ ρ₂, rmax2CurvEig F ρ₁ ρ₂ = iteratedDeriv 3 F ξ / 24) ∧
  (∀ (a C : ℝ), a ≠ 0 → -2 < C → C < -1 →
    ∀ B : ℝ, ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < 1 ∧
      B < |rmax2CurvEig (lcProfile a C 2) ρ₁ ρ₂|) := by
  sorry

end ProjectiveLORegistry

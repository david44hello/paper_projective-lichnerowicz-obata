-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ProjectiveLO.Defs.VSIBlock

/-!
# Standalone Algebraic, Spectral, Dynamical, and Analytic Core Engines (Sections 2–5 & Prop 1.4)

Definitions supporting the 100%-unconditional core theorems of Sections 2, 3, 4, 5, and
Proposition 1.4:
- canonical quadratic normalization (`Lemma 2.1`),
- spectral Riccati ODEs, Riesz trace-projector identity, and Bézout vanishing (`Lemma 3.1`),
- Bolsinov--Matveev single-block normal form and compact-level-set maximum principle
  (`Theorems 4.2 and 4.3`),
- Levi-Civita ODE integration, divided-difference exponent bounds, and `r_max = 2`
  trapezoid-rule curvature blowup (`Section 5.1`),
- `r_max = 1` volume-density trace locking, canonical Jordan-block centralizer quotient
  eigenvalues, Möbius flow, and Gallot--Tanno algebraic closure (`Section 5.2`),
- 2-dimensional Lorentzian null-basis commutator and 3-case algebraic/torus elimination
  (`Proposition 1.4`).
-/

@[expose] public section

namespace ProjectiveLO.CoreEngines

open scoped Matrix
open ProjectiveLO.VSIBlock

/-! ### Section 2: Canonical Quadratic Forms (Lemma 2.1) -/

/-- The three canonical quadratic normal forms for `ℒ_v A = Q(A)`. -/
inductive CanonQuad : Type
  | plusOne
  | logistic
  | square
  deriving DecidableEq

/-- Real evaluation of a canonical quadratic form `Q(t) ∈ {t² + 1, t(1 - t), t²}`. -/
def CanonQuad.evalR : CanonQuad → ℝ → ℝ
  | .plusOne, t => t ^ 2 + 1
  | .logistic, t => t * (1 - t)
  | .square, t => t ^ 2

/-- Complex evaluation of a canonical quadratic form `Q(z) ∈ {z² + 1, z(1 - z), z²}`. -/
def CanonQuad.evalC : CanonQuad → ℂ → ℂ
  | .plusOne, z => z ^ 2 + 1
  | .logistic, z => z * (1 - z)
  | .square, z => z ^ 2

/-- Matching sign `β̃ ∈ {+1, -1}` in `ℒ_v g = -β̃ (g A + (tr A + C') g)`. -/
def CanonQuad.betaSign : CanonQuad → ℝ
  | .plusOne => -1
  | .logistic => 1
  | .square => -1

/-! ### Section 4: Bolsinov--Matveev Single-Block Normal Form (Theorems 4.2 & 4.3) -/

/-- Canonical coframe matrix `θ` in coordinates `(x₁, ..., x_{k-1}, ρ)` (stored at indices
`0, ..., k - 1`): `θ¹ = dx₁`, `θ^s = dx_s + (s - 1) x_{s-1} dρ` (`2 ≤ s ≤ k - 1`),
`θ^k = Δ dρ`. -/
def bmCoframe (k : ℕ) (Δ : ℝ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b =>
    if a.val = k - 1 then
      if b.val = k - 1 then Δ else 0
    else if a = b then
      1
    else if b.val = k - 1 ∧ 0 < a.val then
      (a.val : ℝ) * x ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
    else
      0

/-- Single-block metric `h₁ = ε ∑_{a=1}^k θ^a ⊗ θ^{k+1-a}` in coordinates `(x₁, ..., x_{k-1}, ρ)`. -/
def bmMetric (k : ℕ) (ε Δ : ℝ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ε • ((bmCoframe k Δ x)ᵀ * Matrix.of (h1Mat k) * bmCoframe k Δ x)

/-- Single-block nilpotent operator `N₁` in coordinates `(x₁, ..., x_{k-1}, ρ)`:
`N₁ ∂_{x₁} = 0`, `N₁ ∂_{x_s} = ∂_{x_{s-1}}` (`2 ≤ s ≤ k - 1`),
`N₁ ∂_ρ = Δ ∂_{x_{k-1}} + ∑_{s=1}^{k-2} s x_s ∂_{x_s}`. -/
def bmNilpCoord (k : ℕ) (Δ : ℝ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun row col =>
    if col.val = k - 1 then
      if row.val + 1 = k - 1 then Δ
      else if row.val + 1 < k - 1 then ((row.val + 1 : ℕ) : ℝ) * x row
      else 0
    else if col.val = row.val + 1 then
      1
    else
      0

/-- Evaluate a real polynomial `p ∈ ℝ[X]` on a matrix `M`. -/
noncomputable def evalPolyMat {n : ℕ} (p : Polynomial ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Polynomial.aeval M p

/-! ### Section 5.1: Levi-Civita Normal Form, Divided Differences, and `r_max = 2` Curvature -/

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

/-- Exact Gaussian curvature eigenvalue `λ = -K_h` of `h = ((ρ₁ - ρ₂)/F(ρ₁)) dρ₁² - ((ρ₁ - ρ₂)/F(ρ₂)) dρ₂²`
expressed in trapezoid-rule form. -/
noncomputable def rmax2CurvEig (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (1 / (2 * (ρ₁ - ρ₂) ^ 3)) *
    (((ρ₁ - ρ₂) / 2) * (deriv F ρ₁ + deriv F ρ₂) - (F ρ₁ - F ρ₂))

/-- Direct Gaussian curvature formula `-((E₁ G₁ + E₂²)/(4 E² G) + (G₁² + E₂ G₂)/(4 E G²))`
for orthogonal diagonal metric `E dρ₁² + G dρ₂²` with `E₂₂ = G₁₁ = 0`. -/
noncomputable def diagMetricNegGaussCurv (E G E₁ E₂ G₁ G₂ : ℝ) : ℝ :=
  -(E₁ * G₁ + E₂ ^ 2) / (4 * E ^ 2 * G) - (G₁ ^ 2 + E₂ * G₂) / (4 * E * G ^ 2)

/-! ### Section 5.2: `r_max = 1` Volume Lock, Centralizer Quotient, and Möbius Flow -/

/-- Bivector endomorphism `(u ∧ v)(w) = g(u, w) v - g(v, w) u ∈ 𝔰𝔬(g)`. -/
def wedgeBivector {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v i * (∑ l : Fin n, g l j * u l) - u i * (∑ l : Fin n, g l j * v l)

/-- Matrix commutator `[X, Y] = X Y - Y X`. -/
def matComm {n : ℕ} {K : Type*} [Ring K] (X Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  X * Y - Y * X

/-- Möbius flow `h_t(x) = x / (e^{-t} + (1 - e^{-t}) x)` solving `∂_t h_t = -h_t² + h_t`. -/
noncomputable def mobiusFlow (t x : ℝ) : ℝ :=
  x / (Real.exp (-t) + (1 - Real.exp (-t)) * x)

/-- Curvature-operator quotient eigenvalue `f'(0) = -B (1 - ρ) / ρ` for a constant `0`-block. -/
noncomputable def fDerivAt0 (B ρ : ℝ) : ℝ :=
  -B * (1 - ρ) / ρ

/-- Curvature-operator quotient eigenvalue `f'(1) = -B ρ / (1 - ρ)` for a constant `1`-block. -/
noncomputable def fDerivAt1 (B ρ : ℝ) : ℝ :=
  -B * ρ / (1 - ρ)

/-! ### Section 1: 2D Lorentzian Surface Algebra (Proposition 1.4) -/

/-- 2-dimensional Lorentzian metric in a null basis `(e_+, e_-)`: `g(e_+, e_-) = 1`, `g(e_±, e_±) = 0`. -/
def gNull2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Generator `J₀ = diag(1, -1)` of `𝔰𝔬(gNull2)`. -/
def J0_2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- General traceless `gNull2`-selfadjoint endomorphism `S = [[0, b], [c, 0]]`. -/
def S2 (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, b; c, 0]


/-- Last coordinate `w_{k-1}` (the `∂_ρ`-component) of a vector `w : Fin k → ℝ` (`0` when `k = 0`). -/
def lastCoord (k : ℕ) (w : Fin k → ℝ) : ℝ :=
  if h : 0 < k then w ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-- Standard basis vector `e_i` in `Fin k → ℝ` (`0` if `i ≥ k`). -/
def basisVec (k : ℕ) (i : ℕ) : Fin k → ℝ :=
  fun j => if j.val = i then 1 else 0

/-- Real matrix of the canonical nilpotent Jordan shift `N` (`N e_a = e_{a-1}`, `N e₁ = 0`). -/
def nilpOpReal (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun c a => nilpMat k a c

end ProjectiveLO.CoreEngines

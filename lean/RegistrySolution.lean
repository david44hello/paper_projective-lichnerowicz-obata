-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Compactness.Compact

import ProjectiveLO.Paper.Theorems

@[expose] public section

namespace ProjectiveLORegistry

open scoped Matrix

/-! ### Shared Canonical Frame Matrix Primitives -/

def h1Mat (k : ℕ) (a b : Fin k) : ℝ :=
  if a.val + b.val + 1 = k then 1 else 0

def nilpMat (k : ℕ) (a b : Fin k) : ℝ :=
  if a.val = b.val + 1 then 1 else 0

/-! ### Part 1 Definitions: Canonical Quadratic Forms (Lemma 3.1) -/

inductive CanonQuad : Type
  | plusOne
  | logistic
  | square
  deriving DecidableEq

def CanonQuad.evalR : CanonQuad → ℝ → ℝ
  | .plusOne, t => t ^ 2 + 1
  | .logistic, t => t * (1 - t)
  | .square, t => t ^ 2

def CanonQuad.evalC : CanonQuad → ℂ → ℂ
  | .plusOne, z => z ^ 2 + 1
  | .logistic, z => z * (1 - z)
  | .square, z => z ^ 2

/-! ### Part 2 Definitions: Bolsinov--Matveev Single-Block Normal Form (Theorems 4.2 & 4.3) -/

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

def bmMetric (k : ℕ) (ε Δ : ℝ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ε • ((bmCoframe k Δ x)ᵀ * Matrix.of (h1Mat k) * bmCoframe k Δ x)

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

noncomputable def evalPolyMat {n : ℕ} (p : Polynomial ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Polynomial.aeval M p

def lastCoord (k : ℕ) (w : Fin k → ℝ) : ℝ :=
  if h : 0 < k then w ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-! ### Part 3 Definitions: Levi-Civita Normal Form, Divided Differences & `r_max = 2` Curvature (Section 5.1) -/

def OpenSimplex (r : ℕ) : Set (Fin r → ℝ) :=
  {ρ | (∀ i : Fin r, 0 < ρ i ∧ ρ i < 1) ∧ StrictMono ρ}

def piProd {r : ℕ} (ρ : Fin r → ℝ) (i : Fin r) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (ρ i - ρ j)

noncomputable def divDiffSum {r : ℕ} (F : Fin r → ℝ → ℝ) (ρ : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, F i (ρ i) / piProd ρ i

noncomputable def uniformDivDiff {r : ℕ} (F : ℝ → ℝ) (ρ : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, F (ρ i) / piProd ρ i

noncomputable def lcProfile (a C : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  a * (1 - t) ^ (-C) * t ^ ((1 + (r : ℝ)) + C)

noncomputable def rmax2CurvEig (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (1 / (2 * (ρ₁ - ρ₂) ^ 3)) *
    (((ρ₁ - ρ₂) / 2) * (deriv F ρ₁ + deriv F ρ₂) - (F ρ₁ - F ρ₂))

noncomputable def diagMetricNegGaussCurv (E G E₁ E₂ G₁ G₂ : ℝ) : ℝ :=
  -(E₁ * G₁ + E₂ ^ 2) / (4 * E ^ 2 * G) - (G₁ ^ 2 + E₂ * G₂) / (4 * E * G ^ 2)

/-! ### Part 4 Definitions: Volume Lock, Jordan Centralizer & Möbius Flow (Section 5.2) -/

def wedgeBivector {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v i * (∑ l : Fin n, g l j * u l) - u i * (∑ l : Fin n, g l j * v l)

def matComm {n : ℕ} {K : Type*} [Ring K] (X Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  X * Y - Y * X

noncomputable def mobiusFlow (t x : ℝ) : ℝ :=
  x / (Real.exp (-t) + (1 - Real.exp (-t)) * x)

noncomputable def fDerivAt0 (B ρ : ℝ) : ℝ :=
  -B * (1 - ρ) / ρ

noncomputable def fDerivAt1 (B ρ : ℝ) : ℝ :=
  -B * ρ / (1 - ρ)

def basisVec (k : ℕ) (i : ℕ) : Fin k → ℝ :=
  fun j => if j.val = i then 1 else 0

def nilpOpReal (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun c a => nilpMat k a c

/-! ### Private Transfer Helper to `ProjectiveLO.Paper` -/

private def toCanonQuad : CanonQuad → ProjectiveLO.CoreEngines.CanonQuad
  | .plusOne => .plusOne
  | .logistic => .logistic
  | .square => .square

private lemma toCanonQuad_evalR (Q : CanonQuad) (t : ℝ) :
    (toCanonQuad Q).evalR t = Q.evalR t := by
  cases Q <;> rfl

private lemma toCanonQuad_eq_logistic {Q : CanonQuad}
    (h : toCanonQuad Q = .logistic) : Q = .logistic := by
  cases Q <;> simp_all [toCanonQuad]

/-! ### Proved Target Theorems (Sections 3–5 Unconditional Core Obstructions) -/

theorem lemma_3_1_spectral_riccati_and_bezout :
  (∀ (Q : CanonQuad) (ρ : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt ρ (Q.evalR (ρ t)) t) →
    (∃ t₁ t₂ : ℝ, ρ t₁ ≠ ρ t₂) →
    (∃ B : ℝ, ∀ t : ℝ, |ρ t| ≤ B) →
    Q = .logistic ∧ ∀ t : ℝ, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
  (∀ (ρ : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt ρ (CanonQuad.logistic.evalR (ρ t)) t) →
    (∃ B : ℝ, ∀ t : ℝ, |ρ t| ≤ B) →
    ∀ t : ℝ, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
  (∀ (ρ0 : ℂ), 0 < ρ0.im → ρ0 ≠ Complex.I →
    ∃ (ρ : ℝ → ℂ) (t0 : ℝ),
      ρ 0 = ρ0 ∧
      (∀ t : ℝ, HasDerivAt ρ (CanonQuad.plusOne.evalC (ρ t)) t) ∧
      1 < (ρ t0).im) ∧
  (∀ (n : ℕ) (P A DP : Matrix (Fin n) (Fin n) ℂ),
    P * P = P → P * A = A * P → DP = P * DP + DP * P →
    Matrix.trace (DP * A) = 0) ∧
  (∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (u : Fin n → ℝ),
    lam.im ≠ 0 → 1 ≤ k →
    (A.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k *ᵥ
        (fun i => (u i : ℂ)) = 0 →
    u = 0) := by
  have h := ProjectiveLO.Paper.lemma_3_1_spectral_riccati_and_bezout
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  intro Q ρ hderiv hnc hbd
  have hderiv' : ∀ t : ℝ, HasDerivAt ρ ((toCanonQuad Q).evalR (ρ t)) t := by
    intro t
    rw [toCanonQuad_evalR]
    exact hderiv t
  obtain ⟨hQ, hrange⟩ := h.1 (toCanonQuad Q) ρ hderiv' hnc hbd
  exact ⟨toCanonQuad_eq_logistic hQ, hrange⟩

theorem theorem_4_2_and_4_3_single_block_max_principle :
  (∀ (k : ℕ), 2 ≤ k → ∀ (ε Δ ρ0 c : ℝ) (x w : Fin k → ℝ) (χrem : Polynomial ℝ),
    dotProduct
      (evalPolyMat χrem ((ρ0 + c) • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) *ᵥ w)
      (bmMetric k ε Δ x *ᵥ ((bmNilpCoord k Δ x) ^ (k - 1) *ᵥ w)) =
    ε * χrem.eval (ρ0 + c) * (lastCoord k w) ^ 2 * Δ ^ 2) ∧
  (∀ (χrem : Polynomial ℝ) (μ0 : ℝ),
    (χrem.map (algebraMap ℝ ℂ)).eval (μ0 : ℂ) ≠ 0 → χrem.eval μ0 ≠ 0) ∧
  (∀ (μ0 : ℝ) (μ : ℂ), μ.im ≠ 0 →
    (((μ0 : ℂ) - μ) * ((μ0 : ℂ) - starRingEnd ℂ μ) = ((Complex.normSq ((μ0 : ℂ) - μ) : ℝ) : ℂ)) ∧
    0 < Complex.normSq ((μ0 : ℂ) - μ)) ∧
  (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] (J : K → ℝ) (p0 : K) (k1 : ℕ),
    2 ≤ k1 → Continuous J → 0 < J p0 →
    (∀ q : K, 0 < J q →
      ∃ (Cq Δq ε : ℝ) (γ : ℝ → K),
        0 < Cq ∧ 0 < Δq ∧ 0 < ε ∧ J q = Cq * Δq ^ 2 ∧
        ∀ t ∈ Set.Ico (0 : ℝ) ε, J (γ t) = Cq * (Δq + ((k1 - 1 : ℕ) : ℝ) * t) ^ 2) →
    False) :=
  ProjectiveLO.Paper.theorem_4_2_and_4_3_single_block_max_principle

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
      B < |rmax2CurvEig (lcProfile a C 2) ρ₁ ρ₂|) :=
  ProjectiveLO.Paper.section_5_1_divided_difference_and_rmax2_blowup

theorem section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno :
  (∀ (C ρ t : ℝ), 0 < ρ → ρ < 1 → (t = 0 ∨ t = 1) →
    -t - (ρ + C) + ρ * (1 - ρ) / (t - ρ) = -C - 1) ∧
  (∀ (m : ℕ) (C Vol : ℝ), 1 ≤ m → 0 < Vol →
    (1 / 2 : ℝ) * (-C - 1) * (m : ℝ) * Vol = 0 → C = -1) ∧
  (∀ (k : ℕ), 2 ≤ k → ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    let X := wedgeBivector (ε • Matrix.of (h1Mat k)) (basisVec k 0) (basisVec k 1)
    let N := nilpOpReal k
    matComm X N = (-2 * ε) • (N ^ (k - 1)) ∧
    matComm X N ≠ 0 ∧
    (∀ m : ℕ, 2 ≤ m → matComm X (N ^ m) = 0) ∧
    (∀ (c0 : ℝ) (P : Polynomial ℝ) (RX : Matrix (Fin k) (Fin k) ℝ),
      matComm RX (c0 • 1 + N) = matComm X (evalPolyMat P (c0 • 1 + N)) →
      matComm (RX - (P.derivative.eval c0) • X) (c0 • 1 + N) = 0)) ∧
  (∀ (x : ℝ), 0 < x → x < 1 →
    (∀ t : ℝ, 0 < mobiusFlow t x ∧ mobiusFlow t x < 1 ∧
      HasDerivAt (fun s => mobiusFlow s x) (mobiusFlow t x * (1 - mobiusFlow t x)) t) ∧
    (∀ B : ℝ, B ≠ 0 → ∀ M : ℝ,
      (∃ t : ℝ, M < |fDerivAt0 B (mobiusFlow t x)|) ∧
      (∃ t : ℝ, M < |fDerivAt1 B (mobiusFlow t x)|))) ∧
  (∀ (n : ℕ) (B ρ : ℝ), 1 ≤ n →
    ((n : ℝ) * (B * (ρ - 1)) + B * ρ = B * (((n + 1 : ℕ) : ℝ) * ρ - (n : ℝ))) ∧
    ((n : ℝ) * (B * (ρ - 1)) + B * (((n - 1 : ℕ) : ℝ) + ρ) =
      B * (((n + 1 : ℕ) : ℝ) * ρ - 1))) ∧
  (∀ {V : Type} (g : V → V → ℝ) (dμ lamFlat : V → ℝ) (B0 : ℝ),
    (∀ X Y : V, g X Y = g Y X) →
    (∀ X : V, dμ X = 2 * B0 * lamFlat X) →
    ∀ X Y Z : V,
      dμ X * g Y Z + B0 * (g X Y * lamFlat Z + lamFlat Y * g X Z) =
        B0 * (2 * lamFlat X * g Y Z + lamFlat Y * g X Z + lamFlat Z * g X Y)) :=
  ProjectiveLO.Paper.section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno

end ProjectiveLORegistry

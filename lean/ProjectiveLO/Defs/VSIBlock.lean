-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.WithBot

/-!
# All-Orders VSI Obstruction for Single Real Jordan Blocks of Size `k ≥ 4` (Proposition 6.1)

Differential-algebraic formalization of the Bolsinov--Matveev single-block normal form
`(h₁, L₁)` for arbitrary block size `k ≥ 4`:
- the coordinate ring of polynomials in `x₁, ..., x_{k-2}` over smooth functions of
  `(ρ, x_{k-1})` on `Δ = F(ρ) + (k - 1) x_{k-1} ≠ 0`,
- the exact canonical frame `(e₁, ..., e_k)` and Koszul Levi-Civita connection `∇`,
- recursive covariant curvature derivatives `∇^m R` (`m ≥ 0`) and coordinate degree `ν`,
- complete metric contractions of `(h₁, h₁⁻¹, N, R, ∇R, ∇²R, ...)`,
- the curvature operator `ℛ : 𝔰𝔬(h₁) → 𝔰𝔬(h₁)`,
- the exact covariant derivative `∇Λ` and its polynomial expansion in `N`,
- the concrete `k = 4` Riemann, Ricci, scalar, and trace-free Weyl tensors.
-/

@[expose] public section

namespace ProjectiveLO.VSIBlock

/-- Differential base ring of smooth functions in `(ρ, x_{k-1})` on `Δ ≠ 0`
equipped with commuting `ℝ`-derivations `dRho = ∂_ρ` and `dY = ∂_{x_{k-1}}`
and invertible `Δ` satisfying `∂_{x_{k-1}} Δ = k - 1`. -/
structure DiffBase (k : ℕ) (R : Type*) [CommRing R] [Algebra ℝ R] where
  dRho : R →ₗ[ℝ] R
  dY : R →ₗ[ℝ] R
  dRho_mul : ∀ a b : R, dRho (a * b) = dRho a * b + a * dRho b
  dY_mul : ∀ a b : R, dY (a * b) = dY a * b + a * dY b
  comm : ∀ a : R, dRho (dY a) = dY (dRho a)
  delta : R
  invDelta : R
  delta_mul_inv : delta * invDelta = 1
  dY_delta : dY delta = ((k - 1 : ℕ) : ℝ) • (1 : R)

/-- The open coordinate domain `Ω_F = {(ρ, y) ∈ ℝ² | F(ρ) + (k - 1) y ≠ 0}`. -/
def vsiOmega (k : ℕ) (F : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | F p.1 + ((k - 1 : ℕ) : ℝ) * p.2 ≠ 0}

/-- The open coordinate domain `U_F = {x ∈ ℝ^k | F(x_{k-1}) + (k - 1) x_{k-2} ≠ 0}`
for coordinates `(x₁, ..., x_{k-1}, ρ)` stored at indices `0, ..., k - 1`. -/
def vsiCoordDomain (k : ℕ) (F : ℝ → ℝ) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ |
    ∃ (h1 : k - 1 < k) (h2 : k - 2 < k),
      F (x ⟨k - 1, h1⟩) + ((k - 1 : ℕ) : ℝ) * x ⟨k - 2, h2⟩ ≠ 0}

/-- The polynomial coordinate ring `R[x₁, ..., x_{k-2}]` over a differential base `R`. -/
abbrev VSIRing (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial (Fin (k - 2)) R

/-- Apply a base `ℝ`-linear derivation coefficientwise to a polynomial in `x₁, ..., x_{k-2}`. -/
noncomputable def mapCoeffDeriv {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (p : VSIRing k R) : VSIRing k R :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (d (p.coeff m))

/-- Weighted coordinate degree `ν` assigning `ν(x_j) = (k - 1) - j` (`1 ≤ j ≤ k - 2`,
i.e., `k - 2 - j.val` for 0-based `j : Fin (k - 2)`) and `ν(φ) = 0` for nonzero base
coefficients `φ ∈ R` (`ν(0) = ⊥`). -/
noncomputable def weightedDeg (k : ℕ) {R : Type*} [CommRing R] (p : VSIRing k R) : WithBot ℕ :=
  p.support.sup fun m => ((∑ j : Fin (k - 2), m j * (k - 2 - j.val) : ℕ) : WithBot ℕ)

/-- Canonical frame derivations `e₁, ..., e_k` acting on `VSIRing k R`:
- `e_a = ∂_{x_a}` (`1 ≤ a ≤ k - 2`),
- `e_{k-1} = ∂_{x_{k-1}}`,
- `e_k = Δ⁻¹ (∂_ρ - ∑_{j=2}^{k-1} (j - 1) x_{j-1} ∂_{x_j})`. -/
noncomputable def eFrame (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p : VSIRing k R) : VSIRing k R :=
  if h : i.val < k - 2 then
    MvPolynomial.pderiv ⟨i.val, h⟩ p
  else if i.val = k - 2 then
    mapCoeffDeriv B.dY p
  else
    MvPolynomial.C B.invDelta *
      (mapCoeffDeriv B.dRho p
        - ∑ j : Fin (k - 2),
            if hj : j.val + 1 < k - 2 then
              ((j.val + 1 : ℕ) : ℝ) •
                (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p)
            else
              ((k - 2 : ℕ) : ℝ) •
                (MvPolynomial.X j * mapCoeffDeriv B.dY p))

/-- Anti-diagonal single-block metric `h₁(e_a, e_b) = δ_{a+b, k+1}` (1-based)
in the canonical frame. Since `h₁² = I`, `h₁` is also its own inverse `h₁⁻¹`. -/
def h1Mat (k : ℕ) (a b : Fin k) : ℝ :=
  if a.val + b.val + 1 = k then 1 else 0

/-- Nilpotent operator matrix `N` (`N e_a = e_{a-1}` for `a ≥ 2`, `N e₁ = 0`):
entry `(a, b)` is the `e_b`-component of `N e_a`. -/
def nilpMat (k : ℕ) (a b : Fin k) : ℝ :=
  if a.val = b.val + 1 then 1 else 0

/-- Lowered nilpotent tensor `N_{ab} = h₁(N e_a, e_b) = δ_{a+b, k+2}` (1-based). -/
def nilpLow (k : ℕ) (a b : Fin k) : ℝ :=
  ∑ c : Fin k, nilpMat k a c * h1Mat k c b

/-- Structure constants `c^c_{ab}` of `[e_a, e_b]`: the only nonzero brackets are
`[e_a, e_k] = -a Δ⁻¹ e_{a+1}` (`1 ≤ a ≤ k - 1`) and `[e_k, e_a] = +a Δ⁻¹ e_{a+1}`. -/
noncomputable def cStruct (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) : VSIRing k R :=
  if a.val < k - 1 ∧ b.val = k - 1 ∧ c.val = a.val + 1 then
    MvPolynomial.C (-(((a.val + 1 : ℕ) : ℝ) • B.invDelta))
  else if b.val < k - 1 ∧ a.val = k - 1 ∧ c.val = b.val + 1 then
    MvPolynomial.C ((((b.val + 1 : ℕ) : ℝ) • B.invDelta))
  else
    0

/-- Exact Koszul Levi-Civita connection coefficients `Γ^c_{ab}` of `(h₁, e₁, ..., e_k)`:
- `∇_{e_a} e_b = (k / (2Δ)) δ_{a+b, k} e₁` (`1 ≤ a, b ≤ k - 1`),
- `∇_{e_a} e_k = -(k / (2Δ)) e_{a+1}` (`1 ≤ a ≤ k - 1`),
- `∇_{e_k} e_b = ((2b - k) / (2Δ)) e_{b+1}` (`1 ≤ b ≤ k - 1`),
- `∇_{e_k} e_k = 0`. -/
noncomputable def vsiGamma (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) : VSIRing k R :=
  if a.val < k - 1 ∧ b.val < k - 1 then
    if a.val + b.val + 2 = k ∧ c.val = 0 then
      MvPolynomial.C (((k : ℝ) / 2) • B.invDelta)
    else 0
  else if a.val < k - 1 ∧ b.val = k - 1 then
    if c.val = a.val + 1 then
      MvPolynomial.C (-((k : ℝ) / 2) • B.invDelta)
    else 0
  else if a.val = k - 1 ∧ b.val < k - 1 then
    if c.val = b.val + 1 then
      MvPolynomial.C ((((2 * (b.val + 1) : ℝ) - (k : ℝ)) / 2) • B.invDelta)
    else 0
  else
    0

/-- Lowered connection coefficients `Γ_{abc} = h₁(∇_{e_a} e_b, e_c)`. -/
noncomputable def vsiGammaLow (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) : VSIRing k R :=
  ∑ d : Fin k, vsiGamma k B a b d * MvPolynomial.C ((h1Mat k d c) • (1 : R))

/-- Lowered Riemann curvature tensor
`R_{abcd} = e_a(Γ_{bcd}) - e_b(Γ_{acd}) + ∑_e (Γ^e_{bc} Γ_{aed} - Γ^e_{ac} Γ_{bed} - c^e_{ab} Γ_{ecd})`. -/
noncomputable def vsiRiemannLow (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c d : Fin k) : VSIRing k R :=
  eFrame k B a (vsiGammaLow k B b c d)
    - eFrame k B b (vsiGammaLow k B a c d)
    + ∑ e : Fin k,
        (vsiGamma k B b c e * vsiGammaLow k B a e d
          - vsiGamma k B a c e * vsiGammaLow k B b e d
          - cStruct k B a b e * vsiGammaLow k B e c d)

/-- Recursive `m`-th covariant curvature derivative `∇^m R` with `m + 4` covariant indices:
- `m = 0`: `R_{i₀ i₁ i₂ i₃}`,
- `m + 1`: `(∇_{e_{i₀}} (∇^m R))_{i₁ ... i_{m+4}}`. -/
noncomputable def covDerivR (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : (m : ℕ) → (Fin (m + 4) → Fin k) → VSIRing k R
  | 0, idx => vsiRiemannLow k B (idx 0) (idx 1) (idx 2) (idx 3)
  | m + 1, idx =>
      eFrame k B (idx 0) (covDerivR k B m (fun r => idx r.succ))
        - ∑ r : Fin (m + 4), ∑ e : Fin k,
            vsiGamma k B (idx 0) (idx r.succ) e *
              covDerivR k B m (Function.update (fun j => idx j.succ) r e)

/-- Elementary tensor factors appearing in a complete metric contraction. -/
inductive VSIFactor : Type
  | metric
  | nilpotent
  | covR (m : ℕ)

/-- Number of covariant index slots of each factor (`2` for `h₁, N`; `m + 4` for `∇^m R`). -/
def VSIFactor.arity : VSIFactor → ℕ
  | .metric => 2
  | .nilpotent => 2
  | .covR m => m + 4

/-- Evaluate a single factor on an assignment of frame indices to its covariant slots. -/
noncomputable def evalFactor (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : (f : VSIFactor) → (Fin f.arity → Fin k) → VSIRing k R
  | .metric => fun idx : Fin 2 → Fin k => MvPolynomial.C ((h1Mat k (idx 0) (idx 1)) • (1 : R))
  | .nilpotent => fun idx : Fin 2 → Fin k => MvPolynomial.C ((nilpLow k (idx 0) (idx 1)) • (1 : R))
  | .covR m => fun idx : Fin (m + 4) → Fin k => covDerivR k B m idx

/-- Disjoint union of all covariant index slots of a finite family of factors. -/
abbrev ContractionSlot {s : ℕ} (L : Fin s → VSIFactor) : Type :=
  (j : Fin s) × Fin (L j).arity

/-- A complete metric pairing matches all covariant slots of `L` into `p` inverse-metric pairs. -/
structure CompletePairing {s : ℕ} (L : Fin s → VSIFactor) (p : ℕ) where
  equiv : Fin p ⊕ Fin p ≃ ContractionSlot L

/-- Complete metric contraction of the factors `L` along a complete inverse-metric pairing `P`. -/
noncomputable def completeContraction (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) {s p : ℕ} (L : Fin s → VSIFactor) (P : CompletePairing L p) :
    VSIRing k R :=
  ∑ assign : ContractionSlot L → Fin k,
    (∏ j : Fin s, evalFactor k B (L j) (fun a => assign ⟨j, a⟩)) *
      (∏ r : Fin p,
        MvPolynomial.C
          ((h1Mat k (assign (P.equiv (Sum.inl r))) (assign (P.equiv (Sum.inr r)))) • (1 : R)))

/-- Ordered bivector basis indices `{(a, b) | a < b}` spanning `𝔰𝔬(h₁)`. -/
abbrev BivectorIdx (k : ℕ) : Type :=
  {p : Fin k × Fin k // p.1 < p.2}

/-- Matrix of the curvature operator `ℛ : 𝔰𝔬(h₁) → 𝔰𝔬(h₁)` in the basis `{e_a ∧ e_b : a < b}`:
column `(a, b)`, row `(c, d)` equals `∑_{p,q} h₁^{cp} h₁^{dq} R_{abpq}`. -/
noncomputable def curvOpMatrix (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : Matrix (BivectorIdx k) (BivectorIdx k) (VSIRing k R) :=
  fun cd ab =>
    ∑ p : Fin k, ∑ q : Fin k,
      MvPolynomial.C ((h1Mat k cd.1.1 p * h1Mat k cd.1.2 q) • (1 : R)) *
        vsiRiemannLow k B ab.1.1 ab.1.2 p q

/-- Sinjukov gradient vector `Λ = (1/2) grad_{h₁}(k ρ) = (k / (2Δ)) e₁`. -/
noncomputable def vsiLambda (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (c : Fin k) : VSIRing k R :=
  if c.val = 0 then MvPolynomial.C (((k : ℝ) / 2) • B.invDelta) else 0

/-- Matrix of the covariant derivative `∇Λ` in the canonical frame:
entry `(c, a)` is the `e_c`-component of `∇_{e_a} Λ`. -/
noncomputable def nablaLambdaMat (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : Matrix (Fin k) (Fin k) (VSIRing k R) :=
  fun c a =>
    eFrame k B a (vsiLambda k B c)
      + ∑ b : Fin k, vsiGamma k B a b c * vsiLambda k B b

/-- Matrix of the nilpotent operator `N` acting on frame vectors:
entry `(c, a)` is the `e_c`-component of `N e_a` (`1` iff `a = c + 1`). -/
noncomputable def nilpOpMat (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R] :
    Matrix (Fin k) (Fin k) (VSIRing k R) :=
  fun c a => MvPolynomial.C ((nilpMat k a c) • (1 : R))

/-- Concrete `k = 4` coordinate functions on `{(x₁, x₂, x₃, ρ) : Fin 4 → ℝ | Δ ≠ 0}`:
`Δ(x) = F(ρ) + 3 x₃` and `Ψ(x) = F'(ρ) - 6 x₂`. -/
def k4Delta (F : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  F (x 3) + 3 * x 2

noncomputable def k4Psi (F : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv F (x 3) - 6 * x 1

/-- Exact `k = 4` directional derivative `e_a` on real-valued functions of `(x₁, x₂, x₃, ρ)`. -/
noncomputable def k4DirDeriv (F : ℝ → ℝ) (a : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  match a with
  | 0 => deriv (fun t => f (Function.update x 0 t)) (x 0)
  | 1 => deriv (fun t => f (Function.update x 1 t)) (x 1)
  | 2 => deriv (fun t => f (Function.update x 2 t)) (x 2)
  | 3 =>
      (k4Delta F x)⁻¹ *
        (deriv (fun t => f (Function.update x 3 t)) (x 3)
          - x 0 * deriv (fun t => f (Function.update x 1 t)) (x 1)
          - 2 * x 1 * deriv (fun t => f (Function.update x 2 t)) (x 2))

/-- Concrete `k = 4` Koszul Levi-Civita connection `Γ^c_{ab}(x)` evaluated at `x : Fin 4 → ℝ`. -/
noncomputable def k4Gamma (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  if a.val < 3 ∧ b.val < 3 then
    if a.val + b.val + 2 = 4 ∧ c.val = 0 then 2 / k4Delta F x else 0
  else if a.val < 3 ∧ b.val = 3 then
    if c.val = a.val + 1 then -2 / k4Delta F x else 0
  else if a.val = 3 ∧ b.val < 3 then
    if c.val = b.val + 1 then ((2 * (b.val + 1) : ℝ) - 4) / (2 * k4Delta F x) else 0
  else 0

/-- Concrete `k = 4` lowered connection coefficients `Γ_{abc}(x)`. -/
noncomputable def k4GammaLow (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  ∑ d : Fin 4, k4Gamma F x a b d * h1Mat 4 d c

/-- Concrete `k = 4` structure constants `c^c_{ab}(x)`. -/
noncomputable def k4Struct (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  if a.val < 3 ∧ b.val = 3 ∧ c.val = a.val + 1 then -((a.val + 1 : ℕ) : ℝ) / k4Delta F x
  else if b.val < 3 ∧ a.val = 3 ∧ c.val = b.val + 1 then ((b.val + 1 : ℕ) : ℝ) / k4Delta F x
  else 0

/-- Concrete `k = 4` lowered Riemann curvature `R_{abcd}(x)`. -/
noncomputable def k4Riemann (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  k4DirDeriv F a (fun y => k4GammaLow F y b c d) x
    - k4DirDeriv F b (fun y => k4GammaLow F y a c d) x
    + ∑ e : Fin 4,
        (k4Gamma F x b c e * k4GammaLow F x a e d
          - k4Gamma F x a c e * k4GammaLow F x b e d
          - k4Struct F x a b e * k4GammaLow F x e c d)

/-- Concrete `k = 4` Ricci tensor `Ric_{bd}(x) = ∑_{a,c} h₁^{ac} R_{abdc}(x)`. -/
noncomputable def k4Ricci (F : ℝ → ℝ) (x : Fin 4 → ℝ) (b d : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, h1Mat 4 a c * k4Riemann F x a b d c

/-- Concrete `k = 4` scalar curvature `S(x) = ∑_{b,d} h₁^{bd} Ric_{bd}(x)`. -/
noncomputable def k4Scalar (F : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ b : Fin 4, ∑ d : Fin 4, h1Mat 4 b d * k4Ricci F x b d

/-- Concrete `k = 4` trace-free Weyl tensor
`W_{abcd} = R_{abcd} + (1/2)(h_{ac} Ric_{bd} - h_{ad} Ric_{bc} - h_{bc} Ric_{ad} + h_{bd} Ric_{ac})`. -/
noncomputable def k4Weyl (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  k4Riemann F x a b c d
    + (1 / 2 : ℝ) *
        (h1Mat 4 a c * k4Ricci F x b d
          - h1Mat 4 a d * k4Ricci F x b c
          - h1Mat 4 b c * k4Ricci F x a d
          + h1Mat 4 b d * k4Ricci F x a c)


/-- Convenience alias for the last frame derivation `e_k` (`0` when `k = 0`). -/
noncomputable def eLast (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (p : VSIRing k R) : VSIRing k R :=
  if h : 0 < k then eFrame k B ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ p else 0

end ProjectiveLO.VSIBlock

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Noncompact Complete-Flow Warped-Product Model (Proposition 1.5)

Explicit definitions for the noncompact manifold `(0, 1)_ρ × N^{n-1}` equipped with
`g = dρ² / (4ρ(1 - ρ)) + ρ g₀`, complete projective non-affine vector field
`v = ρ(1 - ρ) ∂_ρ`, Sinjukov tensor `A = ρ ∂_ρ ⊗ dρ`, warped-product sectional
curvatures under `ρ = sin² t`, and finite geodesic length `π / 2`.
-/

@[expose] public section

namespace ProjectiveLO.NoncompactModel

/-- Explicit global flow `Φ_t(ρ) = ρ e^t / (1 - ρ + ρ e^t)` of `v = ρ(1 - ρ) ∂_ρ` on `(0, 1)`. -/
noncomputable def noncompactFlow (t ρ : ℝ) : ℝ :=
  (ρ * Real.exp t) / (1 - ρ + ρ * Real.exp t)

/-- Radial profile function `v^ρ(ρ) = ρ(1 - ρ)` of the projective vector field `v`. -/
def warpV (ρ : ℝ) : ℝ :=
  ρ * (1 - ρ)

/-- Warped-product metric `g = dρ² / (4ρ(1 - ρ)) ⊕ ρ g₀` in coordinate basis `(∂_ρ, ∂_{y_i})`. -/
noncomputable def gWarp {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => 1 / (4 * ρ * (1 - ρ))) 0 0 (ρ • g0)

/-- Sinjukov `(1,1)`-tensor `A = ρ ∂_ρ ⊗ dρ ⊕ 0` in coordinate basis `(∂_ρ, ∂_{y_i})`. -/
def sinjukovWarpA (m : ℕ) (ρ : ℝ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => ρ) 0 0 0

/-- Gradient vector `Λ = (1/2) grad_g(tr A) = 2ρ(1 - ρ) ∂_ρ` in coordinate basis. -/
def warpLambda (m : ℕ) (ρ : ℝ) : (Unit ⊕ Fin m) → ℝ
  | Sum.inl () => 2 * ρ * (1 - ρ)
  | Sum.inr _ => 0

/-- 1-form `dρ` in coordinate basis `(∂_ρ, ∂_{y_i})`. -/
def dRho {m : ℕ} : (Unit ⊕ Fin m) → ℝ
  | Sum.inl () => 1
  | Sum.inr _ => 0

/-- Coordinate derivative `∂_a f` on `ρ`-dependent functions `f : ℝ → ℝ`. -/
noncomputable def warpDirDeriv {m : ℕ} (a : Unit ⊕ Fin m) (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  match a with
  | Sum.inl () => deriv f ρ
  | Sum.inr _ => 0

/-- Levi-Civita connection coefficients `Γ^c_{ab}(ρ)` of `gWarp g0` for a flat base metric `g0`. -/
noncomputable def warpGamma {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) :
    (Unit ⊕ Fin m) → (Unit ⊕ Fin m) → (Unit ⊕ Fin m) → ℝ
  | Sum.inl (), Sum.inl (), Sum.inl () => -(1 - 2 * ρ) / (2 * ρ * (1 - ρ))
  | Sum.inl (), Sum.inr i, Sum.inr j => if i = j then 1 / (2 * ρ) else 0
  | Sum.inr i, Sum.inl (), Sum.inr j => if i = j then 1 / (2 * ρ) else 0
  | Sum.inr i, Sum.inr j, Sum.inl () => -2 * ρ * (1 - ρ) * g0 i j
  | _, _, _ => 0

/-- Covariant derivative `(∇_a A)^c_b` of `A` in coordinate basis. -/
noncomputable def covDerivWarpA {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b c : Unit ⊕ Fin m) : ℝ :=
  warpDirDeriv a (fun r => sinjukovWarpA m r c b) ρ
    + ∑ d : Unit ⊕ Fin m, warpGamma g0 ρ a d c * sinjukovWarpA m ρ d b
    - ∑ d : Unit ⊕ Fin m, warpGamma g0 ρ a b d * sinjukovWarpA m ρ c d

/-- Right-hand side `(X^♭ ⊗ Λ + Λ^♭ ⊗ X)^c_b` of Sinjukov's compatibility equation for `X = ∂_a`. -/
noncomputable def sinjukovWarpRHS {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b c : Unit ⊕ Fin m) : ℝ :=
  gWarp g0 ρ a b * warpLambda m ρ c
    + (∑ d : Unit ⊕ Fin m, gWarp g0 ρ d b * warpLambda m ρ d) * (if c = a then 1 else 0)

/-- Lie derivative `(ℒ_v gWarp)_{ab}` in coordinate basis for `v = ρ(1 - ρ) ∂_ρ`. -/
noncomputable def lieDerivV_gWarp {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b : Unit ⊕ Fin m) : ℝ :=
  warpV ρ * deriv (fun r => gWarp g0 r a b) ρ
    + (if a = Sum.inl () then deriv warpV ρ else 0) * gWarp g0 ρ (Sum.inl ()) b
    + gWarp g0 ρ a (Sum.inl ()) * (if b = Sum.inl () then deriv warpV ρ else 0)

/-- Covariant derivative `(∇_a (ℒ_v gWarp))_{bc}` in coordinate basis. -/
noncomputable def covDeriv_lieV_gWarp {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b c : Unit ⊕ Fin m) : ℝ :=
  warpDirDeriv a (fun r => lieDerivV_gWarp g0 r b c) ρ
    - ∑ d : Unit ⊕ Fin m, warpGamma g0 ρ a b d * lieDerivV_gWarp g0 ρ d c
    - ∑ d : Unit ⊕ Fin m, lieDerivV_gWarp g0 ρ b d * warpGamma g0 ρ a c d

/-- Expected projective connection-variation tensor `-(1/2)(dρ ⊗ Id + Id ⊗ dρ)`. -/
noncomputable def warpProjTensor {m : ℕ} (a b c : Unit ⊕ Fin m) : ℝ :=
  -(1 / 2 : ℝ) * (dRho a * (if c = b then 1 else 0) + dRho b * (if c = a then 1 else 0))

/-- Warped-product sectional curvature `K(∂_t, Y) = -f''(t) / f(t)` for warping function `f(t) = sin t`. -/
noncomputable def warpSectCurvMixed (t : ℝ) : ℝ :=
  -(deriv (deriv Real.sin) t) / Real.sin t

/-- Warped-product horizontal sectional curvature `K(Y, Z) = (K_{g₀} - cos² t) / sin² t`
for a nondegenerate horizontal 2-plane of base sectional curvature `K_{g₀}`. -/
noncomputable def warpSectCurvHoriz (K_g0 t : ℝ) : ℝ :=
  (K_g0 - (Real.cos t) ^ 2) / (Real.sin t) ^ 2

/-- Radial arc-length integrand `1 / (2 √(ρ(1 - ρ)))` for `g_{ρρ} = 1 / (4ρ(1 - ρ))`. -/
noncomputable def radialArcIntegrand (ρ : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (ρ * (1 - ρ)))

end ProjectiveLO.NoncompactModel

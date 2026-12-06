-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Heisenberg Nilmanifold Sharpness Model (Theorem 1.2)

Explicit definitions for the closed connected indefinite pseudo-Riemannian manifolds
`M^3 × T^{n-3}` of every indefinite signature `(p, q)` with `n = p + q ≥ 3`,
extending the 3-dimensional Lorentzian Heisenberg construction of Boubel and Mounoud.
-/

@[expose] public section

namespace ProjectiveLO.Heisenberg

/-- The discrete integer Heisenberg group `Heis_3(ℤ)` with deck multiplication
`(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ + a₂ + c₁ * b₂, b₁ + b₂, c₁ + c₂)`. -/
@[ext]
structure Heis3Z where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

/-- Generator `γ₁(x, y, z) = (x + 1, y, z)`. -/
def gamma1 : Heis3Z := ⟨1, 0, 0⟩

/-- Generator `γ₂(x, y, z) = (x, y + 1, z)`. -/
def gamma2 : Heis3Z := ⟨0, 1, 0⟩

/-- Generator `γ₃(x, y, z) = (x + y, y, z + 1)`. -/
def gamma3 : Heis3Z := ⟨0, 0, 1⟩

/-- Identity element `(0, 0, 0)` of `Heis_3(ℤ)`. -/
def heisOne : Heis3Z := ⟨0, 0, 0⟩

/-- Multiplication in `Heis_3(ℤ)`. -/
def heisMul (g₁ g₂ : Heis3Z) : Heis3Z :=
  ⟨g₁.a + g₂.a + g₁.c * g₂.b, g₁.b + g₂.b, g₁.c + g₂.c⟩

/-- Inverse in `Heis_3(ℤ)`. -/
def heisInv (g : Heis3Z) : Heis3Z :=
  ⟨-g.a + g.c * g.b, -g.b, -g.c⟩

instance : One Heis3Z := ⟨heisOne⟩
instance : Mul Heis3Z := ⟨heisMul⟩
instance : Inv Heis3Z := ⟨heisInv⟩

theorem heisMul_assoc (g₁ g₂ g₃ : Heis3Z) :
    heisMul (heisMul g₁ g₂) g₃ = heisMul g₁ (heisMul g₂ g₃) := by
  cases g₁; cases g₂; cases g₃
  simp only [heisMul, Heis3Z.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem heisMul_one_mul (g : Heis3Z) : heisMul heisOne g = g := by
  cases g
  simp only [heisMul, heisOne, Heis3Z.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem heisMul_mul_one (g : Heis3Z) : heisMul g heisOne = g := by
  cases g
  simp only [heisMul, heisOne, Heis3Z.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem heisMul_inv_mul_cancel (g : Heis3Z) : heisMul (heisInv g) g = heisOne := by
  cases g
  simp only [heisMul, heisInv, heisOne, Heis3Z.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

instance : Group Heis3Z where
  mul_assoc := heisMul_assoc
  one_mul := heisMul_one_mul
  mul_one := heisMul_mul_one
  inv_mul_cancel := heisMul_inv_mul_cancel

/-- Deck action of `Heis_3(ℤ)` on `ℝ³`:
`(a, b, c) · (x, y, z) = (x + a + c * y, y + b, z + c)`. -/
def heisAction (g : Heis3Z) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + (g.a : ℝ) + (g.c : ℝ) * p.2.1, p.2.1 + (g.b : ℝ), p.2.2 + (g.c : ℝ))

theorem heisAction_one_smul (p : ℝ × ℝ × ℝ) : heisAction heisOne p = p := by
  rcases p with ⟨x, y, z⟩
  simp only [heisAction, heisOne, Int.cast_zero, zero_mul, add_zero]

theorem heisAction_mul_smul (g₁ g₂ : Heis3Z) (p : ℝ × ℝ × ℝ) :
    heisAction (heisMul g₁ g₂) p = heisAction g₁ (heisAction g₂ p) := by
  rcases p with ⟨x, y, z⟩
  simp only [heisAction, heisMul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

instance : MulAction Heis3Z (ℝ × ℝ × ℝ) where
  smul := heisAction
  one_smul := heisAction_one_smul
  mul_smul := heisAction_mul_smul

/-- The closed 3-dimensional Heisenberg nilmanifold `M³ = Heis_3(ℤ) \ ℝ³`. -/
abbrev HeisManifold3 : Type :=
  Quotient (MulAction.orbitRel Heis3Z (ℝ × ℝ × ℝ))

/-- The closed `n`-dimensional product manifold `M³ × T^{n-3}`. -/
abbrev HeisTorus (n : ℕ) : Type :=
  HeisManifold3 × (Fin (n - 3) → AddCircle (1 : ℝ))

/-- The strictly positive 1-periodic profile function `L(z) = 2 + cos(2πz)`. -/
noncomputable def heisL (z : ℝ) : ℝ :=
  2 + Real.cos (2 * Real.pi * z)

/-- Global `Heis_3(ℤ)`-invariant frame `(e₁, e₂, e₃) = (∂_x, ∂_y + z ∂_x, ∂_z)` on `ℝ³`. -/
def heisFrameVec (z : ℝ) : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![z, 1, 0]
  | 2 => ![0, 0, 1]

/-- Differential (Jacobian matrix) of the deck transformation `heisAction g`. -/
def heisDiff (g : Heis3Z) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, (g.c : ℝ), 0; 0, 1, 0; 0, 0, 1]

/-- The 3-dimensional Lorentzian metric `g₃ = 2(dx - z dy) dz + L(z)² dy²`
expressed in the global `Heis_3(ℤ)`-invariant frame `(e₁, e₂, e₃)`. -/
noncomputable def g3Frame (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, (heisL z) ^ 2, 0; 1, 0, 0]

/-- Overall sign `σ = +1` when `p ≥ 2` and `σ = -1` when `p = 1` (with `q ≥ 2`). -/
def heisSigma (p : ℕ) : ℝ :=
  if 2 ≤ p then 1 else -1

/-- Complementary flat diagonal signs on the torus factor `T^{n-3}`. -/
def torusDiagSign (p q : ℕ) (i : Fin (p + q - 3)) : ℝ :=
  if 2 ≤ p then (if i.val < p - 2 then 1 else -1) else -1

/-- The product metric `σ g₃ ⊕ g_flat` on `M³ × T^{n-3}` in the global frame. -/
noncomputable def gProductFrame (p q : ℕ) (z : ℝ) :
    Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ :=
  Matrix.fromBlocks (heisSigma p • g3Frame z) 0 0 (Matrix.diagonal (torusDiagSign p q))

/-- Standard diagonal signature matrix with `p` entries `+1` and `q` entries `-1`. -/
def signatureDiag (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal (fun i : Fin (p + q) => if i.val < p then (1 : ℝ) else -1)

/-- Structure constants of `(e₁, e₂, e₃)`: the only nonzero bracket is `[e₂, e₃] = -e₁`. -/
def heisBracket : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 1, 2, 0 => -1
  | 2, 1, 0 => 1
  | _, _, _ => 0

/-- Frame directional derivative on `z`-dependent functions: `e₁(f) = e₂(f) = 0`, `e₃(f) = f'(z)`. -/
noncomputable def heisDirDeriv (a : Fin 3) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  if a = 2 then deriv f z else 0

/-- Levi-Civita connection coefficients `Γ^c_{ab}(z)` of `g₃` in `(e₁, e₂, e₃)`. -/
noncomputable def heisGamma (z : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 1, 1, 0 => -(heisL z) * deriv heisL z
  | 1, 2, 1 => deriv heisL z / heisL z
  | 2, 1, 1 => deriv heisL z / heisL z
  | 2, 1, 0 => 1
  | 2, 2, 1 => -1 / (heisL z) ^ 2
  | _, _, _ => 0

/-- Torsion-freeness and metric-compatibility predicate for a frame connection on `(M³, g₃)`. -/
def IsLeviCivitaOnHeisFrame (Γ : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ z a b c, Γ z a b c - Γ z b a c = heisBracket a b c) ∧
  (∀ z a b c,
    heisDirDeriv a (fun t => g3Frame t b c) z =
      ∑ d : Fin 3, Γ z a b d * g3Frame z d c + ∑ d : Fin 3, g3Frame z b d * Γ z a c d)

/-- Lie derivative `(ℒ_K g₃)(e_a, e_b)` along `K = e₂`. -/
noncomputable def lieDerivK_g3 (z : ℝ) (a b : Fin 3) : ℝ :=
  heisDirDeriv 1 (fun t => g3Frame t a b) z
    - ∑ d : Fin 3, heisBracket 1 a d * g3Frame z d b
    - ∑ d : Fin 3, g3Frame z a d * heisBracket 1 b d

/-- Covariant derivative `(∇_{e_a}(ℒ_K g₃))(e_b, e_c)` on `(M³, g₃)`. -/
noncomputable def covDeriv_lieK_g3 (z : ℝ) (a b c : Fin 3) : ℝ :=
  heisDirDeriv a (fun t => lieDerivK_g3 t b c) z
    - ∑ d : Fin 3, heisGamma z a b d * lieDerivK_g3 z d c
    - ∑ d : Fin 3, lieDerivK_g3 z b d * heisGamma z a c d

/-- Direct Lie derivative `((ℒ_K ∇)_{e_a} e_b)^c` along `K = e₂`. -/
noncomputable def lieDerivK_nabla (z : ℝ) (a b c : Fin 3) : ℝ :=
  heisDirDeriv 1 (fun t => heisGamma t a b c) z
    + ∑ d : Fin 3, heisGamma z a b d * heisBracket 1 d c
    - ∑ d : Fin 3, heisBracket 1 a d * heisGamma z d b c
    - ∑ d : Fin 3, heisBracket 1 b d * heisGamma z a d c

/-- Riemann curvature components `(R^{g₃}(e_a, e_b) e_c)^d` in the global frame. -/
noncomputable def heisRiemann (z : ℝ) (a b c d : Fin 3) : ℝ :=
  heisDirDeriv a (fun t => heisGamma t b c d) z
    + ∑ e : Fin 3, heisGamma z b c e * heisGamma z a e d
    - (heisDirDeriv b (fun t => heisGamma t a c d) z
      + ∑ e : Fin 3, heisGamma z a c e * heisGamma z b e d)
    - ∑ e : Fin 3, heisBracket a b e * heisGamma z e c d

/-- Constant-sectional-curvature predicate `R(e_a, e_b) e_c = κ (g(e_b, e_c) e_a - g(e_a, e_c) e_b)`
for the scaled metric `σ g₃`. -/
def HasConstSectCurvHeis (σ κ : ℝ) : Prop :=
  ∀ z a b c d,
    heisRiemann z a b c d =
      κ * (σ * g3Frame z b c * (if d = a then 1 else 0)
         - σ * g3Frame z a c * (if d = b then 1 else 0))

end ProjectiveLO.Heisenberg

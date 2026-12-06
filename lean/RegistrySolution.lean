-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import ProjectiveLO.Paper.Theorems

@[expose] public section

namespace ProjectiveLORegistry

open scoped Matrix ContDiff

/-! ### Part A: Heisenberg Nilmanifold Sharpness Definitions (Theorem 1.2) -/

@[ext]
structure Heis3Z where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def gamma1 : Heis3Z := ⟨1, 0, 0⟩
def gamma2 : Heis3Z := ⟨0, 1, 0⟩
def gamma3 : Heis3Z := ⟨0, 0, 1⟩
def heisOne : Heis3Z := ⟨0, 0, 0⟩
def heisMul (g₁ g₂ : Heis3Z) : Heis3Z := ⟨g₁.a + g₂.a + g₁.c * g₂.b, g₁.b + g₂.b, g₁.c + g₂.c⟩
def heisInv (g : Heis3Z) : Heis3Z := ⟨-g.a + g.c * g.b, -g.b, -g.c⟩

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

abbrev HeisManifold3 : Type := Quotient (MulAction.orbitRel Heis3Z (ℝ × ℝ × ℝ))
abbrev HeisTorus (n : ℕ) : Type := HeisManifold3 × (Fin (n - 3) → AddCircle (1 : ℝ))
noncomputable def heisL (z : ℝ) : ℝ := 2 + Real.cos (2 * Real.pi * z)

def heisFrameVec (z : ℝ) : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![z, 1, 0]
  | 2 => ![0, 0, 1]

def heisDiff (g : Heis3Z) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, (g.c : ℝ), 0; 0, 1, 0; 0, 0, 1]

noncomputable def g3Frame (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, (heisL z) ^ 2, 0; 1, 0, 0]

def heisSigma (p : ℕ) : ℝ := if 2 ≤ p then 1 else -1

def torusDiagSign (p q : ℕ) (i : Fin (p + q - 3)) : ℝ :=
  if 2 ≤ p then (if i.val < p - 2 then 1 else -1) else -1

noncomputable def gProductFrame (p q : ℕ) (z : ℝ) :
    Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ :=
  Matrix.fromBlocks (heisSigma p • g3Frame z) 0 0 (Matrix.diagonal (torusDiagSign p q))

def signatureDiag (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal (fun i : Fin (p + q) => if i.val < p then (1 : ℝ) else -1)

def heisBracket : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 1, 2, 0 => -1
  | 2, 1, 0 => 1
  | _, _, _ => 0

noncomputable def heisDirDeriv (a : Fin 3) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  if a = 2 then deriv f z else 0

noncomputable def heisGamma (z : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 1, 1, 0 => -(heisL z) * deriv heisL z
  | 1, 2, 1 => deriv heisL z / heisL z
  | 2, 1, 1 => deriv heisL z / heisL z
  | 2, 1, 0 => 1
  | 2, 2, 1 => -1 / (heisL z) ^ 2
  | _, _, _ => 0

def IsLeviCivitaOnHeisFrame (Γ : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ z a b c, Γ z a b c - Γ z b a c = heisBracket a b c) ∧
  (∀ z a b c,
    heisDirDeriv a (fun t => g3Frame t b c) z =
      ∑ d : Fin 3, Γ z a b d * g3Frame z d c + ∑ d : Fin 3, g3Frame z b d * Γ z a c d)

noncomputable def lieDerivK_g3 (z : ℝ) (a b : Fin 3) : ℝ :=
  heisDirDeriv 1 (fun t => g3Frame t a b) z
    - ∑ d : Fin 3, heisBracket 1 a d * g3Frame z d b
    - ∑ d : Fin 3, g3Frame z a d * heisBracket 1 b d

noncomputable def covDeriv_lieK_g3 (z : ℝ) (a b c : Fin 3) : ℝ :=
  heisDirDeriv a (fun t => lieDerivK_g3 t b c) z
    - ∑ d : Fin 3, heisGamma z a b d * lieDerivK_g3 z d c
    - ∑ d : Fin 3, lieDerivK_g3 z b d * heisGamma z a c d

noncomputable def lieDerivK_nabla (z : ℝ) (a b c : Fin 3) : ℝ :=
  heisDirDeriv 1 (fun t => heisGamma t a b c) z
    + ∑ d : Fin 3, heisGamma z a b d * heisBracket 1 d c
    - ∑ d : Fin 3, heisBracket 1 a d * heisGamma z d b c
    - ∑ d : Fin 3, heisBracket 1 b d * heisGamma z a d c

noncomputable def heisRiemann (z : ℝ) (a b c d : Fin 3) : ℝ :=
  heisDirDeriv a (fun t => heisGamma t b c d) z
    + ∑ e : Fin 3, heisGamma z b c e * heisGamma z a e d
    - (heisDirDeriv b (fun t => heisGamma t a c d) z
      + ∑ e : Fin 3, heisGamma z a c e * heisGamma z b e d)
    - ∑ e : Fin 3, heisBracket a b e * heisGamma z e c d

def HasConstSectCurvHeis (σ κ : ℝ) : Prop :=
  ∀ z a b c d,
    heisRiemann z a b c d =
      κ * (σ * g3Frame z b c * (if d = a then 1 else 0)
         - σ * g3Frame z a c * (if d = b then 1 else 0))

/-! ### Part B: Noncompact Warped-Product Definitions (Proposition 1.5) -/

noncomputable def noncompactFlow (t ρ : ℝ) : ℝ :=
  (ρ * Real.exp t) / (1 - ρ + ρ * Real.exp t)

def warpV (ρ : ℝ) : ℝ := ρ * (1 - ρ)

noncomputable def gWarp {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => 1 / (4 * ρ * (1 - ρ))) 0 0 (ρ • g0)

def sinjukovWarpA (m : ℕ) (ρ : ℝ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => ρ) 0 0 0

def warpLambda (m : ℕ) (ρ : ℝ) : (Unit ⊕ Fin m) → ℝ
  | Sum.inl () => 2 * ρ * (1 - ρ)
  | Sum.inr _ => 0

def dRho {m : ℕ} : (Unit ⊕ Fin m) → ℝ
  | Sum.inl () => 1
  | Sum.inr _ => 0

noncomputable def warpDirDeriv {m : ℕ} (a : Unit ⊕ Fin m) (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  match a with
  | Sum.inl () => deriv f ρ
  | Sum.inr _ => 0

noncomputable def warpGamma {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) :
    (Unit ⊕ Fin m) → (Unit ⊕ Fin m) → (Unit ⊕ Fin m) → ℝ
  | Sum.inl (), Sum.inl (), Sum.inl () => -(1 - 2 * ρ) / (2 * ρ * (1 - ρ))
  | Sum.inl (), Sum.inr i, Sum.inr j => if i = j then 1 / (2 * ρ) else 0
  | Sum.inr i, Sum.inl (), Sum.inr j => if i = j then 1 / (2 * ρ) else 0
  | Sum.inr i, Sum.inr j, Sum.inl () => -2 * ρ * (1 - ρ) * g0 i j
  | _, _, _ => 0

noncomputable def covDerivWarpA {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b c : Unit ⊕ Fin m) : ℝ :=
  warpDirDeriv a (fun r => sinjukovWarpA m r c b) ρ
    + ∑ d : Unit ⊕ Fin m, warpGamma g0 ρ a d c * sinjukovWarpA m ρ d b
    - ∑ d : Unit ⊕ Fin m, warpGamma g0 ρ a b d * sinjukovWarpA m ρ c d

noncomputable def sinjukovWarpRHS {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b c : Unit ⊕ Fin m) : ℝ :=
  gWarp g0 ρ a b * warpLambda m ρ c
    + (∑ d : Unit ⊕ Fin m, gWarp g0 ρ d b * warpLambda m ρ d) * (if c = a then 1 else 0)

noncomputable def lieDerivV_gWarp {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b : Unit ⊕ Fin m) : ℝ :=
  warpV ρ * deriv (fun r => gWarp g0 r a b) ρ
    + (if a = Sum.inl () then deriv warpV ρ else 0) * gWarp g0 ρ (Sum.inl ()) b
    + gWarp g0 ρ a (Sum.inl ()) * (if b = Sum.inl () then deriv warpV ρ else 0)

noncomputable def covDeriv_lieV_gWarp {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ)
    (a b c : Unit ⊕ Fin m) : ℝ :=
  warpDirDeriv a (fun r => lieDerivV_gWarp g0 r b c) ρ
    - ∑ d : Unit ⊕ Fin m, warpGamma g0 ρ a b d * lieDerivV_gWarp g0 ρ d c
    - ∑ d : Unit ⊕ Fin m, lieDerivV_gWarp g0 ρ b d * warpGamma g0 ρ a c d

noncomputable def warpProjTensor {m : ℕ} (a b c : Unit ⊕ Fin m) : ℝ :=
  -(1 / 2 : ℝ) * (dRho a * (if c = b then 1 else 0) + dRho b * (if c = a then 1 else 0))

noncomputable def warpSectCurvMixed (t : ℝ) : ℝ := -(deriv (deriv Real.sin) t) / Real.sin t
noncomputable def warpSectCurvHoriz (K_g0 t : ℝ) : ℝ := (K_g0 - (Real.cos t) ^ 2) / (Real.sin t) ^ 2
noncomputable def radialArcIntegrand (ρ : ℝ) : ℝ := 1 / (2 * Real.sqrt (ρ * (1 - ρ)))

/-! ### Part C: All-Orders VSI Single-Block Definitions (Proposition 6.1) -/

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

def vsiOmega (k : ℕ) (F : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | F p.1 + ((k - 1 : ℕ) : ℝ) * p.2 ≠ 0}

abbrev VSIRing (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial (Fin (k - 2)) R

noncomputable def mapCoeffDeriv {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (p : VSIRing k R) : VSIRing k R :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (d (p.coeff m))

noncomputable def weightedDeg (k : ℕ) {R : Type*} [CommRing R] (p : VSIRing k R) : WithBot ℕ :=
  p.support.sup fun m => ((∑ j : Fin (k - 2), m j * (k - 2 - j.val) : ℕ) : WithBot ℕ)

noncomputable def eFrame (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p : VSIRing k R) : VSIRing k R :=
  if h : i.val < k - 2 then MvPolynomial.pderiv ⟨i.val, h⟩ p
  else if i.val = k - 2 then mapCoeffDeriv B.dY p
  else MvPolynomial.C B.invDelta *
    (mapCoeffDeriv B.dRho p - ∑ j : Fin (k - 2),
      if hj : j.val + 1 < k - 2 then
        ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p)
      else ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY p))

noncomputable def eLast (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (p : VSIRing k R) : VSIRing k R :=
  if h : 0 < k then eFrame k B ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ p else 0

def h1Mat (k : ℕ) (a b : Fin k) : ℝ := if a.val + b.val + 1 = k then 1 else 0
def nilpMat (k : ℕ) (a b : Fin k) : ℝ := if a.val = b.val + 1 then 1 else 0
def nilpLow (k : ℕ) (a b : Fin k) : ℝ := ∑ c : Fin k, nilpMat k a c * h1Mat k c b

noncomputable def cStruct (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) : VSIRing k R :=
  if a.val < k - 1 ∧ b.val = k - 1 ∧ c.val = a.val + 1 then
    MvPolynomial.C (-(((a.val + 1 : ℕ) : ℝ) • B.invDelta))
  else if b.val < k - 1 ∧ a.val = k - 1 ∧ c.val = b.val + 1 then
    MvPolynomial.C ((((b.val + 1 : ℕ) : ℝ) • B.invDelta))
  else 0

noncomputable def vsiGamma (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) : VSIRing k R :=
  if a.val < k - 1 ∧ b.val < k - 1 then
    if a.val + b.val + 2 = k ∧ c.val = 0 then MvPolynomial.C (((k : ℝ) / 2) • B.invDelta) else 0
  else if a.val < k - 1 ∧ b.val = k - 1 then
    if c.val = a.val + 1 then MvPolynomial.C (-((k : ℝ) / 2) • B.invDelta) else 0
  else if a.val = k - 1 ∧ b.val < k - 1 then
    if c.val = b.val + 1 then
      MvPolynomial.C ((((2 * (b.val + 1) : ℝ) - (k : ℝ)) / 2) • B.invDelta)
    else 0
  else 0

noncomputable def vsiGammaLow (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) : VSIRing k R :=
  ∑ d : Fin k, vsiGamma k B a b d * MvPolynomial.C ((h1Mat k d c) • (1 : R))

noncomputable def vsiRiemannLow (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c d : Fin k) : VSIRing k R :=
  eFrame k B a (vsiGammaLow k B b c d) - eFrame k B b (vsiGammaLow k B a c d) +
    ∑ e : Fin k, (vsiGamma k B b c e * vsiGammaLow k B a e d
      - vsiGamma k B a c e * vsiGammaLow k B b e d - cStruct k B a b e * vsiGammaLow k B e c d)

noncomputable def covDerivR (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : (m : ℕ) → (Fin (m + 4) → Fin k) → VSIRing k R
  | 0, idx => vsiRiemannLow k B (idx 0) (idx 1) (idx 2) (idx 3)
  | m + 1, idx =>
      eFrame k B (idx 0) (covDerivR k B m (fun r => idx r.succ))
        - ∑ r : Fin (m + 4), ∑ e : Fin k,
            vsiGamma k B (idx 0) (idx r.succ) e *
              covDerivR k B m (Function.update (fun j => idx j.succ) r e)

inductive VSIFactor : Type | metric | nilpotent | covR (m : ℕ)

def VSIFactor.arity : VSIFactor → ℕ | .metric => 2 | .nilpotent => 2 | .covR m => m + 4

noncomputable def evalFactor (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : (f : VSIFactor) → (Fin f.arity → Fin k) → VSIRing k R
  | .metric => fun idx : Fin 2 → Fin k => MvPolynomial.C ((h1Mat k (idx 0) (idx 1)) • (1 : R))
  | .nilpotent => fun idx : Fin 2 → Fin k => MvPolynomial.C ((nilpLow k (idx 0) (idx 1)) • (1 : R))
  | .covR m => fun idx : Fin (m + 4) → Fin k => covDerivR k B m idx

abbrev ContractionSlot {s : ℕ} (L : Fin s → VSIFactor) : Type := (j : Fin s) × Fin (L j).arity

structure CompletePairing {s : ℕ} (L : Fin s → VSIFactor) (p : ℕ) where
  equiv : Fin p ⊕ Fin p ≃ ContractionSlot L

noncomputable def completeContraction (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) {s p : ℕ} (L : Fin s → VSIFactor) (P : CompletePairing L p) :
    VSIRing k R :=
  ∑ assign : ContractionSlot L → Fin k,
    (∏ j : Fin s, evalFactor k B (L j) (fun a => assign ⟨j, a⟩)) *
      (∏ r : Fin p,
        MvPolynomial.C
          ((h1Mat k (assign (P.equiv (Sum.inl r))) (assign (P.equiv (Sum.inr r)))) • (1 : R)))

abbrev BivectorIdx (k : ℕ) : Type := {p : Fin k × Fin k // p.1 < p.2}

noncomputable def curvOpMatrix (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : Matrix (BivectorIdx k) (BivectorIdx k) (VSIRing k R) :=
  fun cd ab => ∑ p : Fin k, ∑ q : Fin k,
    MvPolynomial.C ((h1Mat k cd.1.1 p * h1Mat k cd.1.2 q) • (1 : R)) *
      vsiRiemannLow k B ab.1.1 ab.1.2 p q

noncomputable def vsiLambda (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (c : Fin k) : VSIRing k R :=
  if c.val = 0 then MvPolynomial.C (((k : ℝ) / 2) • B.invDelta) else 0

noncomputable def nablaLambdaMat (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) : Matrix (Fin k) (Fin k) (VSIRing k R) :=
  fun c a => eFrame k B a (vsiLambda k B c) + ∑ b : Fin k, vsiGamma k B a b c * vsiLambda k B b

noncomputable def nilpOpMat (k : ℕ) {R : Type*} [CommRing R] [Algebra ℝ R] :
    Matrix (Fin k) (Fin k) (VSIRing k R) :=
  fun c a => MvPolynomial.C ((nilpMat k a c) • (1 : R))

def k4Delta (F : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ := F (x 3) + 3 * x 2
noncomputable def k4Psi (F : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ := deriv F (x 3) - 6 * x 1

noncomputable def k4DirDeriv (F : ℝ → ℝ) (a : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  match a with
  | 0 => deriv (fun t => f (Function.update x 0 t)) (x 0)
  | 1 => deriv (fun t => f (Function.update x 1 t)) (x 1)
  | 2 => deriv (fun t => f (Function.update x 2 t)) (x 2)
  | 3 => (k4Delta F x)⁻¹ * (deriv (fun t => f (Function.update x 3 t)) (x 3)
      - x 0 * deriv (fun t => f (Function.update x 1 t)) (x 1)
      - 2 * x 1 * deriv (fun t => f (Function.update x 2 t)) (x 2))

noncomputable def k4Gamma (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  if a.val < 3 ∧ b.val < 3 then
    if a.val + b.val + 2 = 4 ∧ c.val = 0 then 2 / k4Delta F x else 0
  else if a.val < 3 ∧ b.val = 3 then
    if c.val = a.val + 1 then -2 / k4Delta F x else 0
  else if a.val = 3 ∧ b.val < 3 then
    if c.val = b.val + 1 then ((2 * (b.val + 1) : ℝ) - 4) / (2 * k4Delta F x) else 0
  else 0

noncomputable def k4GammaLow (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  ∑ d : Fin 4, k4Gamma F x a b d * h1Mat 4 d c

noncomputable def k4Struct (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  if a.val < 3 ∧ b.val = 3 ∧ c.val = a.val + 1 then -((a.val + 1 : ℕ) : ℝ) / k4Delta F x
  else if b.val < 3 ∧ a.val = 3 ∧ c.val = b.val + 1 then ((b.val + 1 : ℕ) : ℝ) / k4Delta F x
  else 0

noncomputable def k4Riemann (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  k4DirDeriv F a (fun y => k4GammaLow F y b c d) x - k4DirDeriv F b (fun y => k4GammaLow F y a c d) x
    + ∑ e : Fin 4, (k4Gamma F x b c e * k4GammaLow F x a e d
      - k4Gamma F x a c e * k4GammaLow F x b e d - k4Struct F x a b e * k4GammaLow F x e c d)

noncomputable def k4Ricci (F : ℝ → ℝ) (x : Fin 4 → ℝ) (b d : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, h1Mat 4 a c * k4Riemann F x a b d c

noncomputable def k4Scalar (F : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ b : Fin 4, ∑ d : Fin 4, h1Mat 4 b d * k4Ricci F x b d

noncomputable def k4Weyl (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c d : Fin 4) : ℝ :=
  k4Riemann F x a b c d + (1 / 2 : ℝ) *
    (h1Mat 4 a c * k4Ricci F x b d - h1Mat 4 a d * k4Ricci F x b c
      - h1Mat 4 b c * k4Ricci F x a d + h1Mat 4 b d * k4Ricci F x a c)

/-! ### Private Transfer Helpers to `ProjectiveLO.Paper` -/

private def toHeis3Z (g : Heis3Z) : ProjectiveLO.Heisenberg.Heis3Z := ⟨g.a, g.b, g.c⟩
private def ofHeis3Z (g : ProjectiveLO.Heisenberg.Heis3Z) : Heis3Z := ⟨g.a, g.b, g.c⟩

private lemma toHeis3Z_of (g : ProjectiveLO.Heisenberg.Heis3Z) : toHeis3Z (ofHeis3Z g) = g := by
  cases g; rfl
private lemma ofHeis3Z_to (g : Heis3Z) : ofHeis3Z (toHeis3Z g) = g := by
  cases g; rfl

private def heisManifold3Homeomorph : HeisManifold3 ≃ₜ ProjectiveLO.Heisenberg.HeisManifold3 where
  toFun := Quotient.lift (Quotient.mk _) fun a b hab => by
    apply Quotient.sound
    rcases hab with ⟨g, rfl⟩
    exact ⟨toHeis3Z g, rfl⟩
  invFun := Quotient.lift (Quotient.mk _) fun a b hab => by
    apply Quotient.sound
    rcases hab with ⟨g, rfl⟩
    exact ⟨ofHeis3Z g, rfl⟩
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv q := Quotient.inductionOn q fun _ => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

private def toDiffBase {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] (B : DiffBase k R) :
    ProjectiveLO.VSIBlock.DiffBase k R :=
  ⟨B.dRho, B.dY, B.dRho_mul, B.dY_mul, B.comm, B.delta, B.invDelta, B.delta_mul_inv, B.dY_delta⟩

private def ofDiffBase {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : ProjectiveLO.VSIBlock.DiffBase k R) : DiffBase k R :=
  ⟨B.dRho, B.dY, B.dRho_mul, B.dY_mul, B.comm, B.delta, B.invDelta, B.delta_mul_inv, B.dY_delta⟩

private def toVSIFactor : VSIFactor → ProjectiveLO.VSIBlock.VSIFactor
  | .metric => .metric
  | .nilpotent => .nilpotent
  | .covR m => .covR m

private lemma toVSIFactor_arity (f : VSIFactor) : (toVSIFactor f).arity = f.arity := by
  cases f <;> rfl

private def slotEquiv {s : ℕ} (L : Fin s → VSIFactor) :
    ContractionSlot L ≃ ProjectiveLO.VSIBlock.ContractionSlot (fun j => toVSIFactor (L j)) :=
  Equiv.sigmaCongrRight fun j => Equiv.cast (congrArg Fin (toVSIFactor_arity (L j)).symm)

/-! ### Six Unconditional Part I Registry Solutions -/

theorem theorem_1_2_sharpness :
  (gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1) ∧
  (∀ g : Heis3Z, ∀ p : ℝ × ℝ × ℝ, heisAction g p = p → g = 1) ∧
  (∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → ({g : Heis3Z | ∃ p ∈ K, heisAction g p ∈ K}).Finite) ∧
  (∀ p : ℝ × ℝ × ℝ, ∃ g : Heis3Z,
    (heisAction g p).1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (heisAction g p).2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (heisAction g p).2.2 ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ g : Heis3Z, ∀ z : ℝ, ∀ a : Fin 3, heisDiff g *ᵥ heisFrameVec z a = heisFrameVec (z + (g.c : ℝ)) a) ∧
  (∀ g : Heis3Z, ∀ z : ℝ, g3Frame (z + (g.c : ℝ)) = g3Frame z) ∧
  (∀ z : ℝ, 1 ≤ heisL z) ∧
  IsLeviCivitaOnHeisFrame heisGamma ∧
  (∀ Γ, IsLeviCivitaOnHeisFrame Γ → Γ = heisGamma) ∧
  (∀ z a b, lieDerivK_g3 z a b = if a = 2 ∧ b = 2 then 2 else 0) ∧
  (∀ z, lieDerivK_g3 z 2 2 ≠ 0) ∧
  (∀ z a b c, covDeriv_lieK_g3 z a b c = 0) ∧
  (∀ z a b c, lieDerivK_nabla z a b c = 0) ∧
  (∀ z, heisRiemann z 2 1 1 0 = -(heisL z) * deriv (deriv heisL) z) ∧
  (heisRiemann 0 2 1 1 0 = 12 * Real.pi ^ 2 ∧ heisRiemann 0 2 1 1 0 ≠ 0) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → 3 ≤ p + q →
    CompactSpace (HeisTorus (p + q)) ∧ ConnectedSpace (HeisTorus (p + q)) ∧
    (∀ z : ℝ, ∃ (P : Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin (p + q)) ℝ)
        (Q : Matrix (Fin (p + q)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * gProductFrame p q z * P = signatureDiag p q) ∧
    (∀ κ : ℝ, ¬ HasConstSectCurvHeis (heisSigma p) κ)) := by
  have h := ProjectiveLO.Paper.theorem_1_2_sharpness
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · decide
  · intro g p hp
    have h1 := h.2.1 (toHeis3Z g) p hp
    have h2 : ofHeis3Z (toHeis3Z g) = ofHeis3Z 1 := congrArg ofHeis3Z h1
    rw [ofHeis3Z_to] at h2
    exact h2
  · intro K hK
    have hfin := h.2.2.1 K hK
    refine (hfin.image ofHeis3Z).subset ?_
    intro g hg
    exact ⟨toHeis3Z g, hg, ofHeis3Z_to g⟩
  · intro p
    obtain ⟨g, hg⟩ := h.2.2.2.1 p
    exact ⟨ofHeis3Z g, hg⟩
  · intro g z a
    exact h.2.2.2.2.1 (toHeis3Z g) z a
  · intro g z
    exact h.2.2.2.2.2.1 (toHeis3Z g) z
  · intro p q hp hq hpq
    obtain ⟨hcomp, hconn, hsig, hcurv⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p q hp hq hpq
    let e : ProjectiveLO.Heisenberg.HeisTorus (p + q) ≃ₜ HeisTorus (p + q) :=
      Homeomorph.prodCongr heisManifold3Homeomorph.symm (Homeomorph.refl _)
    have := hcomp
    have := hconn
    refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, hsig, hcurv⟩

theorem proposition_1_5_noncompact :
  (∀ t ρ : ℝ, 0 < ρ → ρ < 1 →
    0 < noncompactFlow t ρ ∧ noncompactFlow t ρ < 1 ∧ noncompactFlow 0 ρ = ρ ∧
    (∀ s : ℝ, noncompactFlow (s + t) ρ = noncompactFlow s (noncompactFlow t ρ)) ∧
    HasDerivAt (fun u => noncompactFlow u ρ) (warpV (noncompactFlow t ρ)) t) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ (P : Matrix (Unit ⊕ Fin ((p - 1) + q)) (Fin (p + q)) ℝ)
      (Q : Matrix (Fin (p + q)) (Unit ⊕ Fin ((p - 1) + q)) ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * gWarp (signatureDiag (p - 1) q) ρ * P = signatureDiag p q) ∧
  (∀ (m : ℕ) (g0 : Matrix (Fin m) (Fin m) ℝ), g0ᵀ = g0 →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (∀ a b c, warpGamma g0 ρ a b c = warpGamma g0 ρ b a c) ∧
      (∀ a b c, warpDirDeriv a (fun r => gWarp g0 r b c) ρ =
        ∑ d, warpGamma g0 ρ a b d * gWarp g0 ρ d c + ∑ d, gWarp g0 ρ b d * warpGamma g0 ρ a c d) ∧
      (∀ a b c, covDerivWarpA g0 ρ a b c = sinjukovWarpRHS g0 ρ a b c) ∧
      (∀ a b, lieDerivV_gWarp g0 ρ a b =
        -(∑ d, gWarp g0 ρ a d * sinjukovWarpA m ρ d b) - (ρ - 1) * gWarp g0 ρ a b) ∧
      (∀ a b c, 2 * (∑ d, warpProjTensor a b d * gWarp g0 ρ d c) =
        covDeriv_lieV_gWarp g0 ρ a b c + covDeriv_lieV_gWarp g0 ρ b a c - covDeriv_lieV_gWarp g0 ρ c a b) ∧
      (warpProjTensor (m := m) (Sum.inl ()) (Sum.inl ()) (Sum.inl ()) ≠ 0)) ∧
  (∀ t : ℝ, 0 < t → t < Real.pi / 2 →
    warpSectCurvMixed t = 1 ∧ (∀ K_g0 : ℝ, warpSectCurvHoriz K_g0 t = 1 + (K_g0 - 1) / (Real.sin t) ^ 2)) ∧
  (warpSectCurvHoriz 0 (Real.pi / 4) ≠ warpSectCurvHoriz 0 (Real.pi / 3) ∧
    warpSectCurvHoriz 0 (Real.pi / 4) ≠ 1) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ = Real.arcsin (1 - 2 * ε)) ∧
  Filter.Tendsto (fun ε : ℝ => ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
  ProjectiveLO.Paper.proposition_1_5_noncompact

theorem proposition_6_1_vsi_all_orders :
  ∀ (k : ℕ), 4 ≤ k → ∀ {R : Type} [CommRing R] [Algebra ℝ R] (B : DiffBase k R),
    (∀ (a b : Fin k) (p : VSIRing k R),
      eFrame k B a (eFrame k B b p) - eFrame k B b (eFrame k B a p) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c p) ∧
    (∀ a b c : Fin k, vsiGamma k B a b c - vsiGamma k B b a c = cStruct k B a b c) ∧
    (∀ a b c : Fin k, vsiGammaLow k B a b c + vsiGammaLow k B a c b = 0) ∧
    (∀ (m : ℕ) (idx : Fin (m + 4) → Fin k), covDerivR k B m idx ≠ 0 →
      weightedDeg k (covDerivR k B m idx) + (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ)
        ≤ ((∑ r : Fin (m + 4), ((idx r).val + 1) : ℕ) : WithBot ℕ)) ∧
    (∀ (s p : ℕ) (L : Fin s → VSIFactor) (P : CompletePairing L p),
      (∃ j : Fin s, L j ≠ .metric) → completeContraction k B L P = 0) ∧
    (∀ r : ℕ, 1 ≤ r → Matrix.trace ((curvOpMatrix k B) ^ r) = 0) ∧
    ((curvOpMatrix k B) ^ (2 * k) = 0) := by
  intro k hk R _ _ B
  have hcov : ∀ (m : ℕ) (idx : Fin (m + 4) → Fin k),
      covDerivR k B m idx = ProjectiveLO.VSIBlock.covDerivR k (toDiffBase B) m idx := by
    intro m
    induction m with
    | zero => intro idx; rfl
    | succ m ih =>
      intro idx
      change eFrame k B (idx 0) (covDerivR k B m (fun r => idx r.succ))
          - ∑ r : Fin (m + 4), ∑ e : Fin k,
              vsiGamma k B (idx 0) (idx r.succ) e *
                covDerivR k B m (Function.update (fun j => idx j.succ) r e) =
        ProjectiveLO.VSIBlock.eFrame k (toDiffBase B) (idx 0)
            (ProjectiveLO.VSIBlock.covDerivR k (toDiffBase B) m (fun r => idx r.succ))
          - ∑ r : Fin (m + 4), ∑ e : Fin k,
              ProjectiveLO.VSIBlock.vsiGamma k (toDiffBase B) (idx 0) (idx r.succ) e *
                ProjectiveLO.VSIBlock.covDerivR k (toDiffBase B) m
                  (Function.update (fun j => idx j.succ) r e)
      simp_rw [ih]
      rfl
  have h := ProjectiveLO.Paper.proposition_6_1_vsi_all_orders k hk (toDiffBase B)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro m idx hne
    rw [hcov m idx] at hne ⊢
    exact h.2.2.2.1 m idx hne
  · intro s p L P ⟨j, hj⟩
    let L' : Fin s → ProjectiveLO.VSIBlock.VSIFactor := fun i => toVSIFactor (L i)
    let P' : ProjectiveLO.VSIBlock.CompletePairing L' p := ⟨P.equiv.trans (slotEquiv L)⟩
    have hj' : ∃ i : Fin s, L' i ≠ .metric := by
      refine ⟨j, ?_⟩
      cases hLj : L j with
      | metric => exact absurd hLj hj
      | nilpotent => simp [L', hLj, toVSIFactor]
      | covR m => simp [L', hLj, toVSIFactor]
    have h0 := h.2.2.2.2.1 s p L' P' hj'
    rw [← h0]
    unfold completeContraction ProjectiveLO.VSIBlock.completeContraction
    refine Fintype.sum_equiv (Equiv.arrowCongr (slotEquiv L) (Equiv.refl (Fin k))) _ _ fun assign => ?_
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hev : ∀ (f : VSIFactor) (idx : Fin f.arity → Fin k),
          evalFactor k B f idx =
            ProjectiveLO.VSIBlock.evalFactor k (toDiffBase B) (toVSIFactor f)
              (idx ∘ (Equiv.cast (congrArg Fin (toVSIFactor_arity f).symm)).symm) := by
        intro f
        cases f with
        | metric => intro idx; rfl
        | nilpotent => intro idx; rfl
        | covR m => intro idx; exact hcov m idx
      exact hev (L i) (fun a => assign ⟨i, a⟩)
    · refine Finset.prod_congr rfl fun r _ => ?_
      simp [P', Equiv.arrowCongr]
      rfl

theorem proposition_6_1_smooth_base :
  ∀ (k : ℕ), 4 ≤ k → ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R) (B : DiffBase k R) (eval : R → ℝ × ℝ → ℝ),
      (∀ p ∈ vsiOmega k F, eval B.delta p = F p.1 + ((k - 1 : ℕ) : ℝ) * p.2) ∧
      (∀ p ∈ vsiOmega k F, eval B.invDelta p = (F p.1 + ((k - 1 : ℕ) : ℝ) * p.2)⁻¹) ∧
      (∀ φ ψ, ∀ p ∈ vsiOmega k F, eval (φ + ψ) p = eval φ p + eval ψ p) ∧
      (∀ φ ψ, ∀ p ∈ vsiOmega k F, eval (φ * ψ) p = eval φ p * eval ψ p) ∧
      (∀ (c : ℝ), ∀ p ∈ vsiOmega k F, eval (c • (1 : R)) p = c) ∧
      (∀ φ, ∀ p ∈ vsiOmega k F, HasDerivAt (fun t => eval φ (t, p.2)) (eval (B.dRho φ) p) p.1) ∧
      (∀ φ, ∀ p ∈ vsiOmega k F, HasDerivAt (fun s => eval φ (p.1, s)) (eval (B.dY φ) p) p.2) := by
  intro k hk F hF
  obtain ⟨R, hCR, hAlg, B, eval, hrest⟩ := ProjectiveLO.Paper.proposition_6_1_smooth_base k hk F hF
  exact ⟨R, hCR, hAlg, ofDiffBase B, eval, hrest⟩

theorem proposition_6_1_nabla_lambda :
  ∀ (k : ℕ), 4 ≤ k → ∀ {R : Type} [CommRing R] [Algebra ℝ R] (B : DiffBase k R),
    nablaLambdaMat k B =
      (MvPolynomial.C (σ := Fin (k - 2)) (-(((k * (k - 2) : ℕ) : ℝ) / 4) • (B.invDelta * B.invDelta))) •
          ((nilpOpMat k (R := R)) ^ (k - 2))
        + (MvPolynomial.C (σ := Fin (k - 2)) (-((k : ℝ) / 2) • (B.invDelta * B.invDelta))
            * eLast k B (MvPolynomial.C B.delta)) • ((nilpOpMat k (R := R)) ^ (k - 1)) ∧
    (∀ c : Fin k → VSIRing k R,
      nablaLambdaMat k B = ∑ m : Fin k, c m • ((nilpOpMat k (R := R)) ^ m.val) →
        ∀ i : Fin k, i.val = 1 → c i = 0) :=
  fun k hk _ _ _ B => ProjectiveLO.Paper.proposition_6_1_nabla_lambda k hk (toDiffBase B)

theorem proposition_6_1_k4_weyl :
  ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F →
    (∀ x : Fin 4 → ℝ, k4Delta F x ≠ 0 →
      k4Riemann F x 0 2 2 3 = 2 / (k4Delta F x) ^ 2 ∧
      k4Riemann F x 0 3 1 3 = 2 / (k4Delta F x) ^ 2 ∧
      k4Riemann F x 1 2 1 3 = 2 / (k4Delta F x) ^ 2 ∧
      k4Riemann F x 0 3 2 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Riemann F x 1 3 1 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Ricci F x 1 3 = 4 / (k4Delta F x) ^ 2 ∧
      k4Ricci F x 3 1 = 4 / (k4Delta F x) ^ 2 ∧
      k4Ricci F x 2 2 = 4 / (k4Delta F x) ^ 2 ∧
      k4Ricci F x 2 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Ricci F x 3 2 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      (∀ b d : Fin 4, (b, d) ≠ (1, 3) → (b, d) ≠ (3, 1) → (b, d) ≠ (2, 2) →
        (b, d) ≠ (2, 3) → (b, d) ≠ (3, 2) → k4Ricci F x b d = 0) ∧
      k4Scalar F x = 0 ∧
      k4Weyl F x 1 3 1 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 0 3 2 3 = k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 1 2 2 3 = k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 0 2 2 3 = 0 ∧ k4Weyl F x 0 3 1 3 = 0 ∧ k4Weyl F x 1 2 1 3 = 0 ∧
      (∀ a b c d : Fin 4,
        (a = b ∨ c = d ∨
          ((({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 3}, {1, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({0, 3}, {2, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {0, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 2}, {2, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {1, 2}))) →
        k4Weyl F x a b c d = 0)) ∧
    (∀ U : Set (Fin 4 → ℝ), IsOpen U → U.Nonempty → (∀ x ∈ U, k4Delta F x ≠ 0) →
      ∃ x ∈ U, k4Weyl F x 1 3 1 3 ≠ 0) :=
  ProjectiveLO.Paper.proposition_6_1_k4_weyl

end ProjectiveLORegistry

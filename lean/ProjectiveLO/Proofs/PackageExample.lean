-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ProjectiveLO.Proofs.GlobalClosure
import ProjectiveLO.Proofs.Heisenberg

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# The inputs of Theorem 1.1 and Corollary 1.3 hold together for one manifold

The manifold is the closed Heisenberg nilmanifold `(M³, g₃)` of Theorem 1.2, in signature `(2, 1)`.
Functions, vector fields and tensors on `M³ = Heis₃(ℤ) \ ℝ³` are written as smooth
`Heis₃(ℤ)`-invariant component functions on the universal cover `ℝ³`, in the global invariant
frame `(e₁, e₂, e₃)` of `Defs/Heisenberg.lean`. All predicates of `ClosedConnectedManifold` are
the geometric ones:

- the fields are all smooth vector fields on `M³`,
- projective means `ℒ_v ∇ = φ ⊗ Id + Id ⊗ φ`, affine means `ℒ_v ∇ = 0`,
- `D(g)` is the dimension of the space of solutions of Sinjukov's equation,
- the Gallot--Tanno predicate is the third-order equation of Section 5.2, and
- for 'not a quotient of the round sphere' we take the stronger statement that the sectional
  curvature is not constant.

For this manifold `D(g) = 2` and `n = 3`, so it lies in the case of Theorem 1.1 that asks for the
bridge, and `K = e₂` is a projective field on it which is not Killing. The parallel null field
`e₁` gives short direct proofs of the literature statements.
-/

@[expose] public section

namespace ProjectiveLO.PackageExample

open scoped ContDiff
open ProjectiveLO.Heisenberg
open ProjectiveLO.GlobalModel

/-! ## Geometry of `(M³, g₃)` in the invariant frame -/

/-- The universal cover `ℝ³` of `M³`, with coordinates `(x, y, z)`. -/
abbrev Cover : Type := ℝ × ℝ × ℝ

/-- The frame vector `e_a` at the point `p`. -/
noncomputable def frameAt (p : Cover) (a : Fin 3) : Cover :=
  (heisFrameVec p.2.2 a 0, heisFrameVec p.2.2 a 1, heisFrameVec p.2.2 a 2)

/-- The derivative `e_a(f)`. -/
noncomputable def frameDeriv (a : Fin 3) (f : Cover → ℝ) (p : Cover) : ℝ :=
  fderiv ℝ f p (frameAt p a)

/-- A smooth function on `M³`: a smooth `Heis₃(ℤ)`-invariant function on the cover. -/
def IsSmoothOnM (f : Cover → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ (g : Heis3Z) (p : Cover), f (heisAction g p) = f p

/-- Smooth vector fields `v = ∑ₐ vᵃ eₐ` on `M³`. -/
def SmoothField : Type :=
  {v : Fin 3 → Cover → ℝ // ∀ a, IsSmoothOnM (v a)}

/-- The component `[v, e_b]^d`. -/
noncomputable def bracketFrame (v : Fin 3 → Cover → ℝ) (b d : Fin 3) (p : Cover) : ℝ :=
  -frameDeriv b (v d) p + ∑ e : Fin 3, v e p * heisBracket e b d

/-- The component `((ℒ_v ∇)_{e_a} e_b)^c`. -/
noncomputable def lieNabla (v : Fin 3 → Cover → ℝ) (p : Cover) (a b c : Fin 3) : ℝ :=
  ∑ e : Fin 3, v e p * heisDirDeriv e (fun t => heisGamma t a b c) p.2.2
    + ∑ d : Fin 3, heisGamma p.2.2 a b d * bracketFrame v d c p
    - ∑ d : Fin 3, bracketFrame v a d p * heisGamma p.2.2 d b c
    - frameDeriv a (bracketFrame v b c) p
    - ∑ d : Fin 3, bracketFrame v b d p * heisGamma p.2.2 a d c

/-- The component `(ℒ_v g₃)(e_a, e_b)`. -/
noncomputable def lieMetric (v : Fin 3 → Cover → ℝ) (p : Cover) (a b : Fin 3) : ℝ :=
  ∑ e : Fin 3, v e p * heisDirDeriv e (fun t => g3Frame t a b) p.2.2
    - ∑ d : Fin 3, bracketFrame v a d p * g3Frame p.2.2 d b
    - ∑ d : Fin 3, g3Frame p.2.2 a d * bracketFrame v b d p

/-- `v` is Killing: `ℒ_v g₃ = 0`. -/
def IsKillingField (v : SmoothField) : Prop :=
  ∀ p a b, lieMetric v.1 p a b = 0

/-- `v` is affine: `ℒ_v ∇ = 0`. -/
def IsAffineField (v : SmoothField) : Prop :=
  ∀ p a b c, lieNabla v.1 p a b c = 0

/-- `v` is projective: `(ℒ_v ∇)(X, Y) = φ(X) Y + φ(Y) X` for some one-form `φ`. -/
def IsProjectiveField (v : SmoothField) : Prop :=
  ∃ φ : Fin 3 → Cover → ℝ, ∀ p a b c,
    lieNabla v.1 p a b c =
      φ a p * (if c = b then 1 else 0) + φ b p * (if c = a then 1 else 0)

/-- The Hessian component `(∇²α)(e_a, e_b)`. -/
noncomputable def hessFrame (α : Cover → ℝ) (a b : Fin 3) (p : Cover) : ℝ :=
  frameDeriv a (frameDeriv b α) p - ∑ d : Fin 3, heisGamma p.2.2 a b d * frameDeriv d α p

/-- The component `(∇³α)(e_a, e_b, e_c) = (∇_{e_a} ∇²α)(e_b, e_c)`. -/
noncomputable def thirdFrame (α : Cover → ℝ) (p : Cover) (a b c : Fin 3) : ℝ :=
  frameDeriv a (hessFrame α b c) p
    - ∑ d : Fin 3, heisGamma p.2.2 a b d * hessFrame α d c p
    - ∑ d : Fin 3, heisGamma p.2.2 a c d * hessFrame α b d p

/-- There is a non-constant smooth solution on `M³` of the Gallot--Tanno equation
`∇³α(X, Y, Z) = B₀ (2 dα(X) g(Y, Z) + dα(Y) g(X, Z) + dα(Z) g(X, Y))`. -/
def HasGallotTanno (B0 : ℝ) : Prop :=
  ∃ α : Cover → ℝ, IsSmoothOnM α ∧ (∃ p q, α p ≠ α q) ∧
    ∀ p a b c, thirdFrame α p a b c =
      B0 * (2 * frameDeriv a α p * g3Frame p.2.2 b c + frameDeriv b α p * g3Frame p.2.2 a c
        + frameDeriv c α p * g3Frame p.2.2 a b)

/-- The component `((∇_{e_a} A) e_b)^c` of an endomorphism field with `A e_b = ∑_c A b c e_c`. -/
noncomputable def covDerivEnd (A : Fin 3 → Fin 3 → Cover → ℝ) (p : Cover) (a b c : Fin 3) : ℝ :=
  frameDeriv a (A b c) p + ∑ d : Fin 3, A b d p * heisGamma p.2.2 a d c
    - ∑ d : Fin 3, heisGamma p.2.2 a b d * A d c p

/-- The trace of `A`. -/
def traceEnd (A : Fin 3 → Fin 3 → Cover → ℝ) (p : Cover) : ℝ :=
  ∑ d : Fin 3, A d d p

/-- The one-form `Λ^♭ = ½ d(tr A)`. -/
noncomputable def lamFlat (A : Fin 3 → Fin 3 → Cover → ℝ) (b : Fin 3) (p : Cover) : ℝ :=
  1 / 2 * frameDeriv b (traceEnd A) p

/-- The vector field `Λ = ½ grad (tr A)`. -/
noncomputable def lamVec (A : Fin 3 → Fin 3 → Cover → ℝ) (c : Fin 3) (p : Cover) : ℝ :=
  ∑ d : Fin 3, (g3Frame p.2.2)⁻¹ c d * lamFlat A d p

/-- `A` is a smooth `g₃`-selfadjoint endomorphism field on `M³` that solves Sinjukov's equation
`∇_X A = X^♭ ⊗ Λ + Λ^♭ ⊗ X`. -/
def IsSinjukov (A : Fin 3 → Fin 3 → Cover → ℝ) : Prop :=
  (∀ b c, IsSmoothOnM (A b c)) ∧
  (∀ p b c, ∑ d : Fin 3, A b d p * g3Frame p.2.2 d c = ∑ d : Fin 3, g3Frame p.2.2 b d * A c d p) ∧
  ∀ p a b c, covDerivEnd A p a b c =
    g3Frame p.2.2 a b * lamVec A c p + lamFlat A b p * (if c = a then 1 else 0)

/-! ## Calculus on the cover -/

private theorem frameAt_zero (p : Cover) : frameAt p 0 = (1, 0, 0) := by
  simp [frameAt, heisFrameVec]

private theorem frameAt_one (p : Cover) : frameAt p 1 = (p.2.2, 1, 0) := by
  simp [frameAt, heisFrameVec]

private theorem frameAt_two (p : Cover) : frameAt p 2 = (0, 0, 1) := by
  simp [frameAt, heisFrameVec]

private theorem contDiff_frameAt (a : Fin 3) : ContDiff ℝ ∞ (fun p : Cover => frameAt p a) := by
  fin_cases a
  · simp only [Fin.zero_eta, frameAt_zero]; fun_prop
  · simp only [Fin.mk_one, frameAt_one]; fun_prop
  · simp only [Fin.reduceFinMk, frameAt_two]; fun_prop

private theorem contDiff_frameDeriv {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin 3) :
    ContDiff ℝ ∞ (frameDeriv a f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h1.clm_apply (contDiff_frameAt a)

private theorem frameDeriv_const (a : Fin 3) (c : ℝ) (p : Cover) :
    frameDeriv a (fun _ => c) p = 0 := by
  simp [frameDeriv]

private theorem frameDeriv_add {f g : Cover → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a : Fin 3) (p : Cover) :
    frameDeriv a (fun q => f q + g q) p = frameDeriv a f p + frameDeriv a g p := by
  have h1 : DifferentiableAt ℝ f p := (hf.differentiable (by simp)) p
  have h2 : DifferentiableAt ℝ g p := (hg.differentiable (by simp)) p
  unfold frameDeriv
  rw [fderiv_fun_add h1 h2]
  rfl

private theorem frameDeriv_smul {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : Fin 3) (r : ℝ) (p : Cover) :
    frameDeriv a (fun q => r * f q) p = r * frameDeriv a f p := by
  have h1 : DifferentiableAt ℝ f p := (hf.differentiable (by simp)) p
  unfold frameDeriv
  rw [fderiv_const_mul h1]
  rfl

/-- `f` is constant along the straight integral lines of `e₁` (`a = 0`) or `e₂` (`a = 1`). -/
private def LineInv (a : Fin 3) (f : Cover → ℝ) : Prop :=
  ∀ (p : Cover) (t : ℝ), f (p + t • frameAt p a) = f p

private theorem line_z {a : Fin 3} (ha : a ≠ 2) (p : Cover) (t : ℝ) :
    (p + t • frameAt p a).2.2 = p.2.2 := by
  fin_cases a
  · simp [frameAt_zero]
  · simp [frameAt_one]
  · exact absurd rfl ha

private theorem frameAt_line {a : Fin 3} (ha : a ≠ 2) (p : Cover) (t : ℝ) (b : Fin 3) :
    frameAt (p + t • frameAt p a) b = frameAt p b := by
  unfold frameAt
  have h := line_z ha p t
  unfold frameAt at h
  rw [h]

private theorem hasDerivAt_line {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f) {a : Fin 3} (ha : a ≠ 2)
    (p : Cover) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (p + s • frameAt p a))
      (frameDeriv a f (p + t • frameAt p a)) t := by
  have h1 : HasFDerivAt f (fderiv ℝ f (p + t • frameAt p a)) (p + t • frameAt p a) :=
    ((hf.differentiable (by simp)) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => p + s • frameAt p a) (frameAt p a) t := by
    simpa using ((hasDerivAt_id t).smul_const (frameAt p a)).const_add p
  have h3 := h1.comp_hasDerivAt t h2
  unfold frameDeriv
  rw [frameAt_line ha]
  exact h3

private theorem lineInv_of_deriv {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f) {a : Fin 3} (ha : a ≠ 2)
    (h : ∀ p, frameDeriv a f p = 0) : LineInv a f := by
  intro p t
  have hd : ∀ s, HasDerivAt (fun s : ℝ => f (p + s • frameAt p a)) 0 s := by
    intro s
    have := hasDerivAt_line hf ha p s
    rwa [h] at this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa using this

private theorem LineInv.deriv_zero {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f) {a : Fin 3} (ha : a ≠ 2)
    (h : LineInv a f) (p : Cover) : frameDeriv a f p = 0 := by
  have h1 := hasDerivAt_line hf ha p 0
  have h2 : (fun s : ℝ => f (p + s • frameAt p a)) = fun _ => f p := by
    funext s; exact h p s
  rw [h2] at h1
  simpa using h1.unique (hasDerivAt_const (0 : ℝ) (f p))

/-- `e₁` is translation in `x` and commutes with every frame derivative. -/
private theorem LineInv.frameDeriv {f : Cover → ℝ} (h : LineInv 0 f) (b : Fin 3) :
    LineInv 0 (frameDeriv b f) := by
  intro p t
  have h2 : (fun q : Cover => f (q + t • ((1, 0, 0) : Cover))) = f := by
    funext q
    have := h q t
    rwa [frameAt_zero] at this
  have h3 : fderiv ℝ f (p + t • frameAt p 0) = fderiv ℝ f p := by
    rw [frameAt_zero, ← fderiv_comp_add_right, h2]
  unfold PackageExample.frameDeriv
  rw [frameAt_line (by decide), h3]

private theorem bounded_of_smoothOnM {f : Cover → ℝ} (hf : IsSmoothOnM f) :
    ∃ B : ℝ, ∀ p, |f p| ≤ B := by
  have hcube : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := hcube.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  refine ⟨B, fun p => ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := Proofs.theorem_1_2_sharpness.2.2.2.1 p
  have := hB (heisAction g p) ⟨h1, h2, h3⟩
  rwa [hf.2 g p, Real.norm_eq_abs] at this

/-- A function on the closed manifold `M³` whose derivative along `e₁` or `e₂` is constant on
each integral line has derivative zero there, because it is bounded. -/
private theorem slope_zero {f G : Cover → ℝ} (hf : IsSmoothOnM f) {a : Fin 3} (ha : a ≠ 2)
    (hG : LineInv a G) (h : ∀ p, frameDeriv a f p = G p) (p : Cover) : G p = 0 := by
  obtain ⟨B, hB⟩ := bounded_of_smoothOnM hf
  have hd : ∀ s, HasDerivAt (fun s : ℝ => f (p + s • frameAt p a) - s * G p) 0 s := by
    intro s
    have h1 := hasDerivAt_line hf.1 ha p s
    rw [h, hG p s] at h1
    simpa using h1.fun_sub ((hasDerivAt_id' s).mul_const (G p))
  have hc : ∀ s : ℝ, f (p + s • frameAt p a) - s * G p = f p := by
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
    simpa using this
  by_contra hne
  have h1 := hc ((2 * B + 1) / G p)
  rw [div_mul_cancel₀ _ hne] at h1
  have h2 := abs_le.mp (hB (p + ((2 * B + 1) / G p) • frameAt p a))
  have h3 := abs_le.mp (hB p)
  linarith [h2.1, h2.2, h3.1, h3.2]

/-- `e₁ e₁ f = 0` on `M³` forces `f` to be constant along `e₁`. -/
private theorem lineInv_of_second {f : Cover → ℝ} (hf : IsSmoothOnM f)
    (h : ∀ p, frameDeriv 0 (frameDeriv 0 f) p = 0) : LineInv 0 f := by
  have h1 : LineInv 0 (frameDeriv 0 f) :=
    lineInv_of_deriv (contDiff_frameDeriv hf.1 0) (by decide) h
  exact lineInv_of_deriv hf.1 (by decide) (slope_zero hf (by decide) h1 fun _ => rfl)

/-- A function with all three frame derivatives zero is constant. -/
private theorem const_of_frameDeriv {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ a p, frameDeriv a f p = 0) (p q : Cover) : f p = f q := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hf.differentiable (by simp)) (fun r => ?_) p q
  have h0 := h 0 r
  have h1 := h 1 r
  have h2 := h 2 r
  unfold frameDeriv at h0 h1 h2
  rw [frameAt_zero] at h0
  rw [frameAt_one] at h1
  rw [frameAt_two] at h2
  have h3 : fderiv ℝ f r (0, 1, 0) = 0 := by
    have : ((r.2.2, 1, 0) : Cover) = r.2.2 • ((1, 0, 0) : Cover) + (0, 1, 0) := by simp
    rw [this, map_add, map_smul, h0, smul_zero, zero_add] at h1
    exact h1
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = w.1 • ((1, 0, 0) : Cover) + w.2.1 • ((0, 1, 0) : Cover)
      + w.2.2 • ((0, 0, 1) : Cover) := by
    simp
  rw [hw, map_add, map_add, map_smul, map_smul, map_smul, h0, h3, h2]
  simp

private theorem frameDeriv_invariant {f : Cover → ℝ} (hf : IsSmoothOnM f) (a : Fin 3) :
    IsSmoothOnM (frameDeriv a f) := by
  refine ⟨contDiff_frameDeriv hf.1 a, fun g p => ?_⟩
  let T : Cover →L[ℝ] Cover :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (g.c : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hT : heisAction g = fun q => T q + ((g.a : ℝ), (g.b : ℝ), (g.c : ℝ)) := by
    funext q
    rcases q with ⟨x, y, z⟩
    simp only [heisAction, T, Prod.mk.injEq, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_add_mk]
    exact ⟨by ring, trivial⟩
  have h1 : HasFDerivAt (heisAction g) T p := by
    rw [hT]
    exact T.hasFDerivAt.add_const _
  have h2 : HasFDerivAt f (fderiv ℝ f (heisAction g p)) (heisAction g p) :=
    ((hf.1.differentiable (by simp)) _).hasFDerivAt
  have h3 := h2.comp p h1
  have h4 : f ∘ heisAction g = f := by
    funext q; exact hf.2 g q
  rw [h4] at h3
  unfold frameDeriv
  rw [h3.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  fin_cases a
  · simp [frameAt_zero, T]
  · simp [frameAt_one, heisAction, T]
  · simp [frameAt_two, T]

/-! ## Every projective field on `M³` is affine -/

private theorem LineInv.bracketFrame {v : Fin 3 → Cover → ℝ} {b d : Fin 3}
    (hd : LineInv 0 (v d)) (h : ∀ e, heisBracket e b d ≠ 0 → LineInv 0 (v e)) :
    LineInv 0 (bracketFrame v b d) := by
  intro p t
  unfold PackageExample.bracketFrame
  rw [hd.frameDeriv b p t]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : heisBracket e b d = 0
  · simp [he]
  · rw [h e he p t]

private theorem contDiff_bracketFrame {v : Fin 3 → Cover → ℝ} (hv : ∀ a, ContDiff ℝ ∞ (v a))
    (b d : Fin 3) : ContDiff ℝ ∞ (bracketFrame v b d) := by
  have h1 := contDiff_frameDeriv (hv d) b
  unfold bracketFrame
  exact h1.neg.add (ContDiff.sum fun e _ => (hv e).mul contDiff_const)

private theorem bracketFrame_zero (v : Fin 3 → Cover → ℝ) (d : Fin 3) :
    bracketFrame v 0 d = fun p => -1 * frameDeriv 0 (v d) p := by
  funext p
  fin_cases d <;> simp [bracketFrame, heisBracket]

private theorem lieNabla_zero_zero {v : Fin 3 → Cover → ℝ} (hv : ∀ a, ContDiff ℝ ∞ (v a))
    (p : Cover) (c : Fin 3) :
    lieNabla v p 0 0 c = frameDeriv 0 (frameDeriv 0 (v c)) p := by
  unfold lieNabla
  rw [bracketFrame_zero v c, frameDeriv_smul (contDiff_frameDeriv (hv c) 0)]
  fin_cases c <;> simp [heisGamma, heisDirDeriv]

/-- The one-form of a projective field on `M³` vanishes. -/
private theorem projective_form_zero {v : Fin 3 → Cover → ℝ} (hv : ∀ a, IsSmoothOnM (v a))
    {φ : Fin 3 → Cover → ℝ}
    (h : ∀ p a b c, lieNabla v p a b c =
      φ a p * (if c = b then 1 else 0) + φ b p * (if c = a then 1 else 0)) :
    ∀ a p, φ a p = 0 := by
  have hs : ∀ a, ContDiff ℝ ∞ (v a) := fun a => (hv a).1
  have hv1 : LineInv 0 (v 1) := lineInv_of_second (hv 1) fun p => by
    have := h p 0 0 1
    rw [lieNabla_zero_zero hs] at this
    simpa using this
  have hv2 : LineInv 0 (v 2) := lineInv_of_second (hv 2) fun p => by
    have := h p 0 0 2
    rw [lieNabla_zero_zero hs] at this
    simpa using this
  have hφ0 : ∀ p, φ 0 p = 0 := by
    intro p
    have h1 := h p 0 2 2
    have hB : LineInv 0 (bracketFrame v 2 2) := by
      refine hv2.bracketFrame fun e he => ?_
      fin_cases e <;> simp [heisBracket] at he
    have h2 := hB.deriv_zero (contDiff_bracketFrame hs 2 2) (by decide) p
    unfold lieNabla at h1
    rw [h2] at h1
    simpa [heisGamma, heisDirDeriv, Fin.sum_univ_three] using h1.symm
  have hv0 : LineInv 0 (v 0) := lineInv_of_second (hv 0) fun p => by
    have := h p 0 0 0
    rw [lieNabla_zero_zero hs] at this
    simpa [hφ0] using this
  have hall : ∀ a, LineInv 0 (v a) := by
    intro a
    fin_cases a
    · exact hv0
    · exact hv1
    · exact hv2
  have hB : ∀ b d p, frameDeriv 0 (bracketFrame v b d) p = 0 := fun b d p =>
    LineInv.deriv_zero (contDiff_bracketFrame hs b d) (by decide)
      ((hall d).bracketFrame fun e _ => hall e) p
  have hB0 : ∀ d p, bracketFrame v 0 d p = 0 := by
    intro d p
    rw [bracketFrame_zero]
    simp [(hall d).deriv_zero (hs d) (by decide) p]
  intro a p
  fin_cases a
  · exact hφ0 p
  · have h1 := h p 0 1 0
    unfold lieNabla at h1
    rw [hB] at h1
    simpa [heisGamma, heisDirDeriv, Fin.sum_univ_three, hB0] using h1.symm
  · have h1 := h p 0 2 0
    unfold lieNabla at h1
    rw [hB] at h1
    simpa [heisGamma, heisDirDeriv, Fin.sum_univ_three, hB0] using h1.symm

/-- Every projective vector field on `(M³, g₃)` is affine. -/
theorem affine_of_projective (v : SmoothField) (h : IsProjectiveField v) : IsAffineField v := by
  obtain ⟨φ, hφ⟩ := h
  have h0 := projective_form_zero v.2 hφ
  intro p a b c
  rw [hφ, h0, h0]
  simp

/-- Every affine vector field is projective, with `φ = 0`. -/
theorem projective_of_affine (v : SmoothField) (h : IsAffineField v) : IsProjectiveField v :=
  ⟨fun _ _ => 0, fun p a b c => by rw [h p a b c]; simp⟩

/-! ## The field `K = e₂` -/

/-- The field `K = e₂ = ∂_y + z ∂_x` of Theorem 1.2. -/
def fieldK : SmoothField :=
  ⟨fun a _ => if a = 1 then 1 else 0, fun _ => ⟨contDiff_const, fun _ _ => rfl⟩⟩

private theorem bracketFrame_fieldK (b d : Fin 3) :
    bracketFrame fieldK.1 b d = fun _ => heisBracket 1 b d := by
  funext p
  simp [bracketFrame, fieldK, frameDeriv_const]

private theorem lieNabla_fieldK (p : Cover) (a b c : Fin 3) :
    lieNabla fieldK.1 p a b c = lieDerivK_nabla p.2.2 a b c := by
  unfold lieNabla lieDerivK_nabla
  simp only [bracketFrame_fieldK, frameDeriv_const]
  simp [fieldK]

/-- `K` is affine, hence projective. -/
theorem fieldK_affine : IsAffineField fieldK := by
  intro p a b c
  rw [lieNabla_fieldK]
  exact Proofs.theorem_1_2_sharpness.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2 a b c

/-- `K` is not Killing: `(ℒ_K g₃)(e₃, e₃) = 2`. -/
theorem fieldK_not_killing : ¬ IsKillingField fieldK := by
  intro h
  have h1 := h (0, 0, 0) 2 2
  unfold lieMetric at h1
  simp only [bracketFrame_fieldK] at h1
  simp [fieldK, heisDirDeriv, heisBracket, g3Frame, Fin.sum_univ_three] at h1

/-! ## No Gallot--Tanno solution on `M³` -/

private theorem hessFrame_right_zero {α : Cover → ℝ} (hα : IsSmoothOnM α) (h : LineInv 0 α)
    (c : Fin 3) (p : Cover) : hessFrame α c 0 p = 0 := by
  have h1 : PackageExample.frameDeriv 0 α = fun _ => 0 := by
    funext q; exact h.deriv_zero hα.1 (by decide) q
  unfold hessFrame
  rw [h1, frameDeriv_const]
  fin_cases c <;> simp [heisGamma]

private theorem hessFrame_left_zero {α : Cover → ℝ} (hα : IsSmoothOnM α) (h : LineInv 0 α)
    (c : Fin 3) (p : Cover) : hessFrame α 0 c p = 0 := by
  unfold hessFrame
  rw [(h.frameDeriv c).deriv_zero (contDiff_frameDeriv hα.1 c) (by decide) p]
  fin_cases c <;> simp [heisGamma]

private theorem lineInv_of_gallotTanno {α : Cover → ℝ} (hα : IsSmoothOnM α)
    (h : ∀ p, thirdFrame α p 0 0 0 = 0) : LineInv 0 α := by
  have h1 : hessFrame α 0 0 = PackageExample.frameDeriv 0 (PackageExample.frameDeriv 0 α) := by
    funext p
    simp [hessFrame, heisGamma]
  have h2 : ∀ p, PackageExample.frameDeriv 0
      (PackageExample.frameDeriv 0 (PackageExample.frameDeriv 0 α)) p = 0 := by
    intro p
    have := h p
    unfold thirdFrame at this
    rw [h1] at this
    simpa [heisGamma] using this
  have h3 := lineInv_of_second (frameDeriv_invariant hα 0) h2
  exact lineInv_of_second hα (h3.deriv_zero (contDiff_frameDeriv hα.1 0) (by decide))

/-- The Gallot--Tanno equation with `B₀ ≠ 0` has no non-constant solution on `(M³, g₃)`. -/
theorem no_gallotTanno (B0 : ℝ) (hB0 : B0 ≠ 0) : ¬ HasGallotTanno B0 := by
  rintro ⟨α, hα, ⟨p₀, q₀, hne⟩, h⟩
  have hinv : LineInv 0 α := lineInv_of_gallotTanno hα fun p => by
    rw [h p 0 0 0]
    simp [g3Frame]
  have hfun : ∀ c, hessFrame α 0 c = fun _ => 0 := fun c =>
    funext fun p => hessFrame_left_zero hα hinv c p
  have hthird : ∀ p a c, thirdFrame α p a 0 c = 0 := by
    intro p a c
    unfold thirdFrame
    simp only [hfun, frameDeriv_const]
    fin_cases a <;> simp [heisGamma]
  have h0 : ∀ p, frameDeriv 0 α p = 0 := hinv.deriv_zero hα.1 (by decide)
  have h2 : ∀ p, frameDeriv 2 α p = 0 := by
    intro p
    have h1 := h p 2 0 2
    rw [hthird, h0] at h1
    simp [g3Frame] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hB0
    · linarith
  have h1 : ∀ p, frameDeriv 1 α p = 0 := by
    intro p
    have h1 := h p 1 0 2
    rw [hthird, h0, h2] at h1
    simp [g3Frame] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hB0
    · linarith
  refine hne (const_of_frameDeriv hα.1 (fun a p => ?_) p₀ q₀)
  fin_cases a
  · exact h0 p
  · exact h1 p
  · exact h2 p

/-! ## The degree of mobility of `(M³, g₃)` is two -/

private theorem heisL_ne_zero' (z : ℝ) : heisL z ≠ 0 := by
  have := Proofs.theorem_1_2_sharpness.2.2.2.2.2.2.1 z
  linarith

private theorem hasDerivAt_heisL' (z : ℝ) :
    HasDerivAt heisL (-2 * Real.pi * Real.sin (2 * Real.pi * z)) z := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * z) * (2 * Real.pi)) z :=
    (Real.hasDerivAt_cos (2 * Real.pi * z)).comp z h1
  unfold heisL
  convert h2.const_add (2 : ℝ) using 1
  ring

private theorem contDiff_heisL : ContDiff ℝ ∞ heisL := by
  unfold heisL
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private theorem deriv_heisL_quarter : deriv heisL (1 / 4) ≠ 0 := by
  rw [(hasDerivAt_heisL' _).deriv]
  have h : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  rw [h, Real.sin_pi_div_two]
  have := Real.pi_pos
  intro h0
  linarith

private theorem g3Frame_inv (z : ℝ) :
    (g3Frame z)⁻¹ = !![0, 0, 1; 0, 1 / (heisL z) ^ 2, 0; 1, 0, 0] := by
  have hL := heisL_ne_zero' z
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g3Frame, Matrix.mul_apply, Fin.sum_univ_three, hL]

private theorem contDiff_traceEnd {A : Fin 3 → Fin 3 → Cover → ℝ}
    (hA : ∀ b c, IsSmoothOnM (A b c)) : ContDiff ℝ ∞ (traceEnd A) := by
  unfold traceEnd
  exact ContDiff.sum fun d _ => (hA d d).1

private theorem isSmoothOnM_traceEnd {A : Fin 3 → Fin 3 → Cover → ℝ}
    (hA : ∀ b c, IsSmoothOnM (A b c)) : IsSmoothOnM (traceEnd A) := by
  refine ⟨contDiff_traceEnd hA, fun g p => ?_⟩
  unfold traceEnd
  exact Finset.sum_congr rfl fun d _ => (hA d d).2 g p

private theorem lamFlat_add {A B : Fin 3 → Fin 3 → Cover → ℝ}
    (hA : ∀ b c, IsSmoothOnM (A b c)) (hB : ∀ b c, IsSmoothOnM (B b c)) (b : Fin 3) (p : Cover) :
    lamFlat (A + B) b p = lamFlat A b p + lamFlat B b p := by
  have h : traceEnd (A + B) = fun q => traceEnd A q + traceEnd B q := by
    funext q
    simp [traceEnd, Finset.sum_add_distrib]
  unfold lamFlat
  rw [h, frameDeriv_add (contDiff_traceEnd hA) (contDiff_traceEnd hB)]
  ring

private theorem lamFlat_smul {A : Fin 3 → Fin 3 → Cover → ℝ}
    (hA : ∀ b c, IsSmoothOnM (A b c)) (r : ℝ) (b : Fin 3) (p : Cover) :
    lamFlat (r • A) b p = r * lamFlat A b p := by
  have h : traceEnd (r • A) = fun q => r * traceEnd A q := by
    funext q
    simp [traceEnd, Finset.mul_sum]
  unfold lamFlat
  rw [h, frameDeriv_smul (contDiff_traceEnd hA)]
  ring

/-- Sums of solutions of Sinjukov's equation are solutions. -/
theorem IsSinjukov.add {A B : Fin 3 → Fin 3 → Cover → ℝ} (hA : IsSinjukov A)
    (hB : IsSinjukov B) : IsSinjukov (A + B) := by
  refine ⟨fun b c => ⟨(hA.1 b c).1.add (hB.1 b c).1, fun g p => ?_⟩, fun p b c => ?_,
    fun p a b c => ?_⟩
  · simp only [Pi.add_apply, (hA.1 b c).2 g p, (hB.1 b c).2 g p]
  · have h1 := hA.2.1 p b c
    have h2 := hB.2.1 p b c
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, h1, h2]
  · have h1 := hA.2.2 p a b c
    have h2 := hB.2.2 p a b c
    have h3 : frameDeriv a ((A + B) b c) p = frameDeriv a (A b c) p + frameDeriv a (B b c) p :=
      frameDeriv_add (hA.1 b c).1 (hB.1 b c).1 a p
    unfold covDerivEnd lamVec at h1 h2 ⊢
    simp only [h3, lamFlat_add hA.1 hB.1]
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    linear_combination h1 + h2

/-- Multiples of solutions of Sinjukov's equation are solutions. -/
theorem IsSinjukov.smul {A : Fin 3 → Fin 3 → Cover → ℝ} (hA : IsSinjukov A) (r : ℝ) :
    IsSinjukov (r • A) := by
  refine ⟨fun b c => ⟨contDiff_const.mul (hA.1 b c).1, fun g p => ?_⟩, fun p b c => ?_,
    fun p a b c => ?_⟩
  · simp only [Pi.smul_apply, (hA.1 b c).2 g p]
  · have h1 := hA.2.1 p b c
    simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination r * h1
  · have h1 := hA.2.2 p a b c
    have h3 : frameDeriv a ((r • A) b c) p = r * frameDeriv a (A b c) p :=
      frameDeriv_smul (hA.1 b c).1 a r p
    unfold covDerivEnd lamVec at h1 ⊢
    simp only [h3, lamFlat_smul hA.1]
    simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination r * h1

/-- The solution `m Id + s e₁ ⊗ g₃(e₁, ·)` of Sinjukov's equation. -/
def parallelEnd (m s : ℝ) : Fin 3 → Fin 3 → Cover → ℝ :=
  fun b c _ => m * (if c = b then 1 else 0) + s * (if b = 2 ∧ c = 0 then 1 else 0)

theorem isSinjukov_parallelEnd (m s : ℝ) : IsSinjukov (parallelEnd m s) := by
  have htr : ∀ b p, lamFlat (parallelEnd m s) b p = 0 := by
    intro b p
    have : traceEnd (parallelEnd m s) = fun _ => m + m + m := by
      funext q
      simp [traceEnd, parallelEnd, Fin.sum_univ_three]
    rw [lamFlat, this, frameDeriv_const, mul_zero]
  refine ⟨fun b c => ⟨contDiff_const, fun _ _ => rfl⟩, fun p b c => ?_, fun p a b c => ?_⟩
  · fin_cases b <;> fin_cases c <;> simp [parallelEnd, g3Frame, Fin.sum_univ_three, mul_comm]
  · have h1 : frameDeriv a (parallelEnd m s b c) p = 0 := frameDeriv_const a _ p
    unfold covDerivEnd lamVec
    simp only [h1, htr]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [parallelEnd, heisGamma, Fin.sum_univ_three, mul_comm]

/-- The Sinjukov space `𝒜(g₃)` of `M³`. -/
def sinjukovSpace : Submodule ℝ (Fin 3 → Fin 3 → Cover → ℝ) where
  carrier := {A | IsSinjukov A}
  add_mem' := fun hA hB => IsSinjukov.add hA hB
  zero_mem' := by
    have h := isSinjukov_parallelEnd 0 0
    have h0 : parallelEnd 0 0 = 0 := by
      funext b c p
      simp [parallelEnd]
    rwa [h0] at h
  smul_mem' := fun r _ hA => IsSinjukov.smul hA r

private theorem lineInv_mul_z {f : Cover → ℝ} (hf : LineInv 1 f) (h : ℝ → ℝ) :
    LineInv 1 (fun p => h p.2.2 * f p) := by
  intro p t
  simp only [line_z (a := 1) (by decide) p t, hf p t]

/-- The parallel-transport equation `e₃ f = (L'/L) f` with `e₁ f = e₂ f = 0` and a zero at
`(0, 0, 1/4)` has only the zero solution. -/
private theorem zero_of_transport {f : Cover → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ p, frameDeriv 0 f p = 0) (h1 : ∀ p, frameDeriv 1 f p = 0)
    (h2 : ∀ p : Cover, frameDeriv 2 f p = deriv heisL p.2.2 / heisL p.2.2 * f p)
    (hz : f (0, 0, 1 / 4) = 0) (p : Cover) : f p = 0 := by
  have hu : ∀ q : Cover, HasFDerivAt (fun q : Cover => (heisL q.2.2)⁻¹)
      ((-deriv heisL q.2.2 / heisL q.2.2 ^ 2) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := by
    intro q
    have h3 : HasDerivAt heisL (deriv heisL q.2.2) q.2.2 :=
      (hasDerivAt_heisL' q.2.2).differentiableAt.hasDerivAt
    have h4 : HasFDerivAt (fun q : Cover => q.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun i => (heisL i)⁻¹) (f := fun q : Cover => q.2.2) q
      (h3.fun_inv (heisL_ne_zero' _)) h4
  have hF : ContDiff ℝ ∞ (fun q : Cover => f q * (heisL q.2.2)⁻¹) :=
    hf.mul ((contDiff_heisL.comp (contDiff_snd.comp contDiff_snd)).inv
      fun q => heisL_ne_zero' _)
  have hd : ∀ a q, frameDeriv a (fun q : Cover => f q * (heisL q.2.2)⁻¹) q = 0 := by
    intro a q
    have h3 : HasFDerivAt f (fderiv ℝ f q) q := ((hf.differentiable (by simp)) q).hasFDerivAt
    have h4 := (h3.mul (hu q)).fderiv
    have h5 : frameDeriv a (fun q : Cover => f q * (heisL q.2.2)⁻¹) q =
        f q * (-deriv heisL q.2.2 / heisL q.2.2 ^ 2 * (frameAt q a).2.2)
          + (heisL q.2.2)⁻¹ * frameDeriv a f q := by
      unfold frameDeriv
      erw [h4]
      simp
    rw [h5]
    have hL := heisL_ne_zero' q.2.2
    fin_cases a
    · simp [h0, frameAt_zero]
    · simp [h1, frameAt_one]
    · simp only [Fin.reduceFinMk, h2, frameAt_two]
      field_simp
      ring
  have h3 := const_of_frameDeriv hF hd p (0, 0, 1 / 4)
  simp only [hz, zero_mul] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · exact absurd h4 (inv_ne_zero (heisL_ne_zero' _))

/-- Sinjukov tensors on `M³` have `Λ = 0`, because `e₁` is parallel and its lines stay in the
compact manifold. -/
private theorem lamFlat_zero {A : Fin 3 → Fin 3 → Cover → ℝ} (hA : IsSinjukov A) :
    ∀ b p, lamFlat A b p = 0 := by
  obtain ⟨hs, -, he⟩ := hA
  have h002 : ∀ p, frameDeriv 0 (A 0 2) p = 0 := by
    intro p
    have e := he p 0 0 2
    simpa [covDerivEnd, lamVec, g3Frame, heisGamma] using e
  have h202 : ∀ p, frameDeriv 2 (A 0 2) p = 2 * lamFlat A 0 p := by
    intro p
    have e := he p 2 0 2
    simp only [covDerivEnd, lamVec, g3Frame_inv] at e
    simp [g3Frame, heisGamma, Fin.sum_univ_three] at e
    linarith
  have h020 : ∀ p, frameDeriv 0 (A 2 0) p = 2 * lamFlat A 2 p := by
    intro p
    have e := he p 0 2 0
    simp only [covDerivEnd, lamVec, g3Frame_inv] at e
    simp [g3Frame, heisGamma, Fin.sum_univ_three] at e
    linarith
  have h010 : ∀ p, frameDeriv 0 (A 1 0) p = lamFlat A 1 p := by
    intro p
    have e := he p 0 1 0
    simp only [covDerivEnd, lamVec, g3Frame_inv] at e
    simp [g3Frame, heisGamma, Fin.sum_univ_three] at e
    linarith
  have hτ := isSmoothOnM_traceEnd hs
  have hi02 : LineInv 0 (A 0 2) := lineInv_of_deriv (hs 0 2).1 (by decide) h002
  have hiτ : LineInv 0 (traceEnd A) := by
    refine lineInv_of_deriv hτ.1 (by decide) (slope_zero hτ (by decide) ?_ fun _ => rfl)
    intro p t
    have h1 := hi02.frameDeriv 2 p t
    rw [h202, h202] at h1
    unfold lamFlat at h1
    linarith
  have hiΛ : ∀ b, LineInv 0 (lamFlat A b) := by
    intro b p t
    unfold lamFlat
    rw [hiτ.frameDeriv b p t]
  have hz0 : ∀ p, lamFlat A 0 p = 0 := by
    intro p
    unfold lamFlat
    rw [hiτ.deriv_zero hτ.1 (by decide), mul_zero]
  have hz1 : ∀ p, lamFlat A 1 p = 0 := slope_zero (hs 1 0) (by decide) (hiΛ 1) h010
  have hz2 : ∀ p, 2 * lamFlat A 2 p = 0 :=
    slope_zero (hs 2 0) (by decide) (fun p t => by rw [hiΛ 2 p t]) h020
  intro b p
  fin_cases b
  · exact hz0 p
  · exact hz1 p
  · have := hz2 p
    simp only [Fin.reduceFinMk]
    linarith

/-- Every solution of Sinjukov's equation on `M³` is `m Id + s e₁ ⊗ g₃(e₁, ·)`. -/
private theorem sinjukov_classification {A : Fin 3 → Fin 3 → Cover → ℝ} (hA : IsSinjukov A) :
    A = parallelEnd (A 0 0 (0, 0, 0)) (A 2 0 (0, 0, 0)) := by
  have hΛ := lamFlat_zero hA
  obtain ⟨hs, hsym, he⟩ := hA
  have hpar : ∀ p a b c, covDerivEnd A p a b c = 0 := by
    intro p a b c
    rw [he, hΛ]
    simp [lamVec, hΛ]
  have hL := heisL_ne_zero'
  have h1ne : (1 : Fin 3) ≠ 2 := by decide
  -- selfadjointness
  have s01 : ∀ p, A 0 1 p * heisL p.2.2 ^ 2 = A 1 2 p := by
    intro p; have e := hsym p 0 1; simpa [g3Frame, Fin.sum_univ_three] using e
  have s02 : ∀ p, A 0 0 p = A 2 2 p := by
    intro p; have e := hsym p 0 2; simpa [g3Frame, Fin.sum_univ_three] using e
  have s12 : ∀ p, A 1 0 p = heisL p.2.2 ^ 2 * A 2 1 p := by
    intro p; have e := hsym p 1 2; simpa [g3Frame, Fin.sum_univ_three] using e
  -- all components are constant along `e₁`
  have d0 : ∀ b c p, frameDeriv 0 (A b c) p = 0 := by
    intro b c p
    have e := hpar p 0 b c
    fin_cases b <;> fin_cases c <;> simpa [covDerivEnd, heisGamma] using e
  -- `A 0 2 = 0`
  have c02 : ∀ p q, A 0 2 p = A 0 2 q := const_of_frameDeriv (hs 0 2).1 fun a p => by
    have e := hpar p a 0 2
    fin_cases a <;> simpa [covDerivEnd, heisGamma, Fin.sum_univ_three] using e
  have z02 : ∀ p, A 0 2 p = 0 := by
    have h1 : ∀ p, -(deriv heisL p.2.2 / heisL p.2.2) * A 0 2 p = 0 := by
      refine slope_zero (hs 0 1) h1ne
        (lineInv_mul_z (fun p t => c02 _ _) fun z => -(deriv heisL z / heisL z)) fun p => ?_
      have e := hpar p 1 0 1
      simp [covDerivEnd, heisGamma, Fin.sum_univ_three] at e
      linear_combination e
    intro p
    have h2 := h1 (0, 0, 1 / 4)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (neg_ne_zero.mpr (div_ne_zero deriv_heisL_quarter (hL _)))
    · rw [c02 p, h3]
  -- `A 1 2 = 0`
  have d1_12 : ∀ p, frameDeriv 1 (A 1 2) p = 0 := by
    intro p
    have e := hpar p 1 1 2
    simpa [covDerivEnd, heisGamma, Fin.sum_univ_three, z02] using e
  have z12 : ∀ p, A 1 2 p = 0 := by
    refine zero_of_transport (hs 1 2).1 (d0 1 2) d1_12 (fun p => ?_) ?_
    · have e := hpar p 2 1 2
      simp [covDerivEnd, heisGamma, Fin.sum_univ_three, z02] at e
      linear_combination e
    · have h1 : ∀ p : Cover, deriv heisL p.2.2 / heisL p.2.2 * A 1 2 p = 0 := by
        refine slope_zero (hs 2 2) h1ne
          (lineInv_mul_z (lineInv_of_deriv (hs 1 2).1 h1ne d1_12) fun z =>
            deriv heisL z / heisL z) fun p => ?_
        have e := hpar p 1 2 2
        simp [covDerivEnd, heisGamma, Fin.sum_univ_three] at e
        linear_combination e
      rcases mul_eq_zero.mp (h1 (0, 0, 1 / 4)) with h3 | h3
      · exact absurd h3 (div_ne_zero deriv_heisL_quarter (hL _))
      · exact h3
  have z01 : ∀ p, A 0 1 p = 0 := by
    intro p
    have h := s01 p
    rw [z12] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (hL _))
  -- `A 2 2` and `A 1 1` are constant
  have c22 : ∀ p q, A 2 2 p = A 2 2 q := const_of_frameDeriv (hs 2 2).1 fun a p => by
    have e := hpar p a 2 2
    fin_cases a <;> simpa [covDerivEnd, heisGamma, Fin.sum_univ_three, z12] using e
  have c11 : ∀ p q, A 1 1 p = A 1 1 q := const_of_frameDeriv (hs 1 1).1 fun a p => by
    fin_cases a
    · exact d0 1 1 p
    · have e := hpar p 1 1 1
      simpa [covDerivEnd, heisGamma, Fin.sum_univ_three, z12, z01] using e
    · have e := hpar p 2 1 1
      simp [covDerivEnd, heisGamma, Fin.sum_univ_three, z12, z01] at e
      simp only [Fin.reduceFinMk]
      linear_combination e
  -- `A 1 1 = A 0 0`
  have hdiff : ∀ p q, A 1 1 p - A 0 0 p = A 1 1 q - A 0 0 q := by
    intro p q
    rw [s02, s02, c11 p q, c22 p q]
  have e11 : ∀ p, A 1 1 p = A 0 0 p := by
    have h1 : ∀ p : Cover, heisL p.2.2 * deriv heisL p.2.2 * (A 1 1 p - A 0 0 p) = 0 := by
      refine slope_zero (hs 1 0) h1ne
        (lineInv_mul_z (f := fun p => A 1 1 p - A 0 0 p) (fun p t => hdiff _ _) fun z =>
          heisL z * deriv heisL z) fun p => ?_
      have e := hpar p 1 1 0
      simp [covDerivEnd, heisGamma, Fin.sum_univ_three] at e
      linear_combination e
    intro p
    rcases mul_eq_zero.mp (h1 (0, 0, 1 / 4)) with h3 | h3
    · exact absurd h3 (mul_ne_zero (hL _) deriv_heisL_quarter)
    · have := hdiff p (0, 0, 1 / 4)
      linarith
  -- `A 1 0 = 0` and `A 2 1 = 0`
  have d1_10 : ∀ p, frameDeriv 1 (A 1 0) p = 0 := by
    intro p
    have e := hpar p 1 1 0
    simp [covDerivEnd, heisGamma, Fin.sum_univ_three, e11] at e
    linear_combination e
  have r21 : ∀ p, A 2 1 p = A 1 0 p / heisL p.2.2 ^ 2 := by
    intro p
    have := hL p.2.2
    rw [s12]
    field_simp
  have z10 : ∀ p, A 1 0 p = 0 := by
    refine zero_of_transport (hs 1 0).1 (d0 1 0) d1_10 (fun p => ?_) ?_
    · have e := hpar p 2 1 0
      simp [covDerivEnd, heisGamma, Fin.sum_univ_three, e11] at e
      linear_combination e
    · have h1 : ∀ p : Cover, 2 * (deriv heisL p.2.2 / heisL p.2.2) * A 1 0 p = 0 := by
        refine slope_zero (hs 2 0) h1ne
          (lineInv_mul_z (lineInv_of_deriv (hs 1 0).1 h1ne d1_10) fun z =>
            2 * (deriv heisL z / heisL z)) fun p => ?_
        have e := hpar p 1 2 0
        have := hL p.2.2
        simp [covDerivEnd, heisGamma, Fin.sum_univ_three, r21] at e
        have e' : heisL p.2.2 * deriv heisL p.2.2 * (A 1 0 p / heisL p.2.2 ^ 2)
            = deriv heisL p.2.2 / heisL p.2.2 * A 1 0 p := by
          field_simp
        linear_combination e + e'
      rcases mul_eq_zero.mp (h1 (0, 0, 1 / 4)) with h3 | h3
      · exact absurd h3 (mul_ne_zero two_ne_zero (div_ne_zero deriv_heisL_quarter (hL _)))
      · exact h3
  have z21 : ∀ p, A 2 1 p = 0 := by
    intro p; rw [r21, z10, zero_div]
  -- `A 2 0` is constant
  have c20 : ∀ p q, A 2 0 p = A 2 0 q := const_of_frameDeriv (hs 2 0).1 fun a p => by
    have e := hpar p a 2 0
    fin_cases a <;> simpa [covDerivEnd, heisGamma, Fin.sum_univ_three, z10, z21] using e
  have c00 : ∀ p, A 0 0 p = A 0 0 (0, 0, 0) := by
    intro p; rw [s02, s02]; exact c22 _ _
  funext b c p
  fin_cases b <;> fin_cases c <;>
    simp [parallelEnd, z01, z02, z10, z12, z21, e11, ← s02, c00 p, c20 p (0, 0, 0)]

/-- The Sinjukov space of `(M³, g₃)` is spanned by `Id` and `e₁ ⊗ g₃(e₁, ·)`: `D(g₃) = 2`. -/
theorem finrank_sinjukovSpace : Module.finrank ℝ sinjukovSpace = 2 := by
  let Ψ : sinjukovSpace →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun A => (A.1 0 0 (0, 0, 0), A.1 2 0 (0, 0, 0))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Ψ := by
    intro A B hAB
    have h1 := congrArg Prod.fst hAB
    have h2 := congrArg Prod.snd hAB
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    apply Subtype.ext
    rw [sinjukov_classification A.2, sinjukov_classification B.2, h1, h2]
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨m, s⟩
    refine ⟨⟨parallelEnd m s, isSinjukov_parallelEnd m s⟩, ?_⟩
    simp [Ψ, parallelEnd]
  rw [(LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod]
  simp

/-! ## The manifold and the two packages -/

/-- The closed connected Lorentzian nilmanifold `(M³, g₃)` of Theorem 1.2 in signature `(2, 1)`
(the factor `T^{n-3}` is a point for `n = 3`), with the geometric predicates of this file.
For `IsNotRoundSphereQuotient` we take the stronger statement that no `κ` is a constant
sectional curvature of `g₃`. -/
noncomputable def heisExample : ClosedConnectedManifold where
  Point := HeisTorus 3
  topSpace := inferInstance
  compact := by exact (Proofs.theorem_1_2_sharpness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 2 1
    (by decide) (by decide) (by decide)).1
  connected := by exact (Proofs.theorem_1_2_sharpness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 2 1
    (by decide) (by decide) (by decide)).2.1
  p := 2
  q := 1
  Field := SmoothField
  IsProjective := IsProjectiveField
  IsAffine := IsAffineField
  degMobility := Module.finrank ℝ sinjukovSpace
  degMobility_pos := by rw [finrank_sinjukovSpace]; decide
  HasGallotTannoSolution := HasGallotTanno
  IsNotRoundSphereQuotient := ∀ κ : ℝ, ¬ HasConstSectCurvHeis (heisSigma 2) κ

/-- The five literature statements hold for `(M³, g₃)`, by direct proof. -/
theorem heisExample_literature : ExternalLiterature heisExample where
  matveev_2012_dim2 := fun _ _ => affine_of_projective
  deg_one_affine := fun _ => affine_of_projective
  kiosak_matveev_mounoud_ge3 := fun _ _ _ => affine_of_projective
  matveev_mounoud_2010_gallot_tanno := fun B0 _ _ hB0 h => no_gallotTanno B0 hB0 h
  matveev_2007_definite := fun _ _ _ => affine_of_projective

/-- The bridge input of Theorem 1.1 for `(M³, g₃)`. It asks for data only at projective fields
that are not affine, and `M³` has none. -/
def heisExample_bridge (v : heisExample.Field) (hv : heisExample.IsProjective v)
    (hna : ¬ heisExample.IsAffine v) : SmoothD2Bridge heisExample v :=
  absurd (affine_of_projective v hv) hna

/-- **All inputs of Theorem 1.1 hold together for `(M³, g₃)`**, in the case `n = 3`, `D(g) = 2`
that asks for the bridge, and `M³` carries a projective field that is not Killing. -/
theorem theorem_1_1_inputs_hold_together :
    heisExample.IsIndefinite ∧ 3 ≤ heisExample.dim ∧ heisExample.degMobility = 2 ∧
    ExternalLiterature heisExample ∧
    Nonempty (∀ v, heisExample.IsProjective v → ¬ heisExample.IsAffine v →
      3 ≤ heisExample.dim → heisExample.degMobility = 2 → SmoothD2Bridge heisExample v) ∧
    ∃ v : SmoothField, heisExample.IsProjective v ∧ ¬ IsKillingField v :=
  ⟨⟨by decide, by decide⟩, by decide, finrank_sinjukovSpace, heisExample_literature,
    ⟨fun v hv hna _ _ => heisExample_bridge v hv hna⟩,
    fieldK, projective_of_affine _ fieldK_affine, fieldK_not_killing⟩

/-- `Φ` is the time-`t` map of the flow of `v`, lifted to the universal cover. -/
def IsFlowMap (v : SmoothField) (t : ℝ) (Φ : Equiv.Perm Cover) : Prop :=
  ∃ F : ℝ → Cover → Cover, (∀ p, F 0 p = p) ∧
    (∀ p s, HasDerivAt (fun u => F u p) (∑ a : Fin 3, v.1 a (F s p) • frameAt (F s p) a) s) ∧
    ∀ p, Φ p = F t p

/-- The group generated by the flows of the fields with property `P`, lifted to the universal
cover. For the projective (affine) fields its image on `M³` is the identity component of the
projective (affine) group. -/
def flowGroup (P : SmoothField → Prop) : Subgroup (Equiv.Perm Cover) :=
  Subgroup.closure {Φ | ∃ v, P v ∧ ∃ t, IsFlowMap v t Φ}

/-- The context of Corollary 1.3 for `(M³, g₃)` and its universal cover `ℝ³ → M³`. The invariant
fields on the cover are the fields on `M³` by construction, so the descent is the identity. -/
def heisExample_context : Corollary13Context heisExample where
  Proj0EqAff0 := flowGroup IsProjectiveField = flowGroup IsAffineField
  kobayashi_lie_alg_to_group := fun h => by
    have h1 : IsProjectiveField = IsAffineField :=
      funext fun v => propext ⟨h v, projective_of_affine v⟩
    rw [h1]
  CoverField := SmoothField
  IsCoverInvProj := IsProjectiveField
  IsCoverAffine := IsAffineField
  descend := id
  descend_proj := fun _ h => h
  pullback_affine := fun _ h => h

/-- **All inputs of Corollary 1.3 hold together for `(M³, g₃)`** and its universal cover. -/
theorem corollary_1_3_inputs_hold_together :
    heisExample.IsIndefinite ∧ 2 ≤ heisExample.dim ∧ heisExample.IsNotRoundSphereQuotient ∧
    ExternalLiterature heisExample ∧
    Nonempty (∀ v, heisExample.IsProjective v → ¬ heisExample.IsAffine v →
      3 ≤ heisExample.dim → heisExample.degMobility = 2 → SmoothD2Bridge heisExample v) ∧
    Nonempty (∀ v, heisExample.IsProjective v → ¬ heisExample.IsAffine v →
      heisExample.IsIndefinite → 3 ≤ heisExample.dim → heisExample.degMobility = 2 →
      SmoothD2Bridge heisExample v) ∧
    ∃ v, heisExample_context.IsCoverInvProj v ∧ ¬ IsKillingField v :=
  ⟨⟨by decide, by decide⟩, by decide,
    (Proofs.theorem_1_2_sharpness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 2 1
      (by decide) (by decide) (by decide)).2.2.2,
    heisExample_literature, ⟨fun v hv hna _ _ => heisExample_bridge v hv hna⟩,
    ⟨fun v hv hna _ _ _ => heisExample_bridge v hv hna⟩,
    fieldK, projective_of_affine _ fieldK_affine, fieldK_not_killing⟩

/-- Given `ExternalLiterature M` for an indefinite `M` with `n ≥ 3`, bridge data at any field are
contradictory. -/
theorem no_bridge (M : ClosedConnectedManifold) (L : ExternalLiterature M) (hind : M.IsIndefinite)
    (hd : 3 ≤ M.dim) (v : M.Field) (B : SmoothD2Bridge M v) : False := by
  let M' : ClosedConnectedManifold :=
    { M with Field := Unit, IsProjective := fun _ => True, IsAffine := fun _ => False,
             degMobility := 2, degMobility_pos := by decide }
  have hd' : M'.dim = M.dim := rfl
  have L' : ExternalLiterature M' :=
    { matveev_2012_dim2 := fun _ h => by omega
      deg_one_affine := fun h => absurd h (by change ¬ (2 = 1); decide)
      kiosak_matveev_mounoud_ge3 := fun _ _ h => absurd h (by change ¬ (3 ≤ 2); decide)
      matveev_mounoud_2010_gallot_tanno := L.matveev_mounoud_2010_gallot_tanno
      matveev_2007_definite := fun _ h => by
        have h1 : 1 ≤ M'.p := hind.1
        have h2 : 1 ≤ M'.q := hind.2
        omega }
  have B' : SmoothD2Bridge M' () :=
    { canonQuad := B.canonQuad, boundedTraj := B.boundedTraj, boundedTraj_ode := B.boundedTraj_ode
      boundedTraj_nonconst := B.boundedTraj_nonconst, boundedTraj_bdd := B.boundedTraj_bdd
      rMax := B.rMax, rMax_pos := B.rMax_pos, k1 := B.k1, k1_pos := B.k1_pos
      jordanLevelData := B.jordanLevelData, diagRGe2Data := B.diagRGe2Data
      diagR1Data := B.diagR1Data }
  exact Proofs.theorem_1_1_main M' L' hind (fun _ _ _ _ _ => B') () trivial

/-- Given `ExternalLiterature M` for an indefinite `M`, the bridge input of Theorem 1.1 is
equivalent to its conclusion. -/
theorem bridge_iff (M : ClosedConnectedManifold) (L : ExternalLiterature M) (hind : M.IsIndefinite) :
    Nonempty (∀ v, M.IsProjective v → ¬ M.IsAffine v → 3 ≤ M.dim → M.degMobility = 2 →
      SmoothD2Bridge M v) ↔ ∀ v, M.IsProjective v → M.IsAffine v :=
  ⟨fun ⟨h⟩ => Proofs.theorem_1_1_main M L hind h, fun h => ⟨fun v hv hna => absurd (h v hv) hna⟩⟩

end ProjectiveLO.PackageExample

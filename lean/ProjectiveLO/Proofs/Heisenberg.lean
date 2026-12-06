-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.Compact

/-!
# Proof of Theorem 1.2 (Heisenberg Nilmanifold Sharpness Model)
-/

namespace ProjectiveLO.Proofs

open scoped Matrix
open ProjectiveLO.Heisenberg
open ProjectiveLO.Paper

section Helpers

private theorem heis_commutator :
    gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1 := by
  decide

private theorem heisAction_free (g : Heis3Z) (p : ℝ × ℝ × ℝ) (h : heisAction g p = p) :
    g = 1 := by
  rcases p with ⟨x, y, z⟩
  simp only [heisAction, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3⟩
  have hc : g.c = 0 := by
    have : (g.c : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp this
  have hb : g.b = 0 := by
    have : (g.b : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp this
  have ha : g.a = 0 := by
    have h1' : (g.a : ℝ) = 0 := by
      rw [hc, Int.cast_zero, zero_mul, add_zero] at h1
      linarith
    exact Int.cast_eq_zero.mp h1'
  exact Heis3Z.ext ha hb hc

private theorem heisAction_proper (K : Set (ℝ × ℝ × ℝ)) (hK : IsCompact K) :
    ({g : Heis3Z | ∃ p ∈ K, heisAction g p ∈ K}).Finite := by
  by_cases hne : K.Nonempty
  · have h1 : IsCompact ((fun p : ℝ × ℝ × ℝ => |p.1|) '' K) :=
      hK.image (continuous_abs.comp continuous_fst)
    have h2 : IsCompact ((fun p : ℝ × ℝ × ℝ => |p.2.1|) '' K) :=
      hK.image (continuous_abs.comp (continuous_fst.comp continuous_snd))
    have h3 : IsCompact ((fun p : ℝ × ℝ × ℝ => |p.2.2|) '' K) :=
      hK.image (continuous_abs.comp (continuous_snd.comp continuous_snd))
    obtain ⟨M1, hM1⟩ := h1.bddAbove
    obtain ⟨M2, hM2⟩ := h2.bddAbove
    obtain ⟨M3, hM3⟩ := h3.bddAbove
    obtain ⟨M, hM⟩ := exists_nat_gt (max (max M1 M2) (max M3 0))
    have hbound : ∀ p ∈ K, |p.1| ≤ M ∧ |p.2.1| ≤ M ∧ |p.2.2| ≤ M := by
      intro p hp
      refine ⟨?_, ?_, ?_⟩
      · exact le_trans (hM1 ⟨p, hp, rfl⟩)
          (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM.le)
      · exact le_trans (hM2 ⟨p, hp, rfl⟩)
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM.le)
      · exact le_trans (hM3 ⟨p, hp, rfl⟩)
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM.le)
    let B : ℤ := (2 * M + 2 * M * M : ℕ)
    let S : Set (ℤ × ℤ × ℤ) := Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)
    have hSfin : S.Finite :=
      (Set.finite_Icc (-B) B).prod ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))
    let f : Heis3Z → ℤ × ℤ × ℤ := fun g => (g.a, g.b, g.c)
    have hf_inj : Function.Injective f := by
      intro g₁ g₂ h
      simp only [f, Prod.mk.injEq] at h
      exact Heis3Z.ext h.1 h.2.1 h.2.2
    refine (hSfin.preimage hf_inj.injOn).subset ?_
    intro g hg
    rcases hg with ⟨p, hp, hgp⟩
    obtain ⟨hp1, hp2, hp3⟩ := hbound p hp
    obtain ⟨hgp1, hgp2, hgp3⟩ := hbound (heisAction g p) hgp
    simp only [heisAction] at hgp1 hgp2 hgp3
    have hBR : (B : ℝ) = 2 * (M : ℝ) + 2 * (M : ℝ) * (M : ℝ) := by
      simp [B]
    have hM2_le : (2 * (M : ℝ)) ≤ (B : ℝ) := by
      rw [hBR]; nlinarith
    have hc_le2M : |(g.c : ℝ)| ≤ 2 * (M : ℝ) := by
      have : (g.c : ℝ) = (p.2.2 + (g.c : ℝ)) - p.2.2 := by ring
      rw [this]
      exact le_trans (abs_sub _ _) (by linarith)
    have hc_abs : |(g.c : ℝ)| ≤ (B : ℝ) := le_trans hc_le2M hM2_le
    have hb_abs : |(g.b : ℝ)| ≤ (B : ℝ) := by
      have hb1 : |(g.b : ℝ)| ≤ 2 * (M : ℝ) := by
        have : (g.b : ℝ) = (p.2.1 + (g.b : ℝ)) - p.2.1 := by ring
        rw [this]
        exact le_trans (abs_sub _ _) (by linarith)
      exact le_trans hb1 hM2_le
    have ha_abs : |(g.a : ℝ)| ≤ (B : ℝ) := by
      have ha_eq : (g.a : ℝ) =
          (p.1 + (g.a : ℝ) + (g.c : ℝ) * p.2.1) - p.1 - (g.c : ℝ) * p.2.1 := by ring
      rw [ha_eq, hBR]
      have htri1 : |(p.1 + (g.a : ℝ) + (g.c : ℝ) * p.2.1) - p.1 - (g.c : ℝ) * p.2.1|
          ≤ |(p.1 + (g.a : ℝ) + (g.c : ℝ) * p.2.1) - p.1| + |(g.c : ℝ) * p.2.1| := abs_sub _ _
      have htri2 : |(p.1 + (g.a : ℝ) + (g.c : ℝ) * p.2.1) - p.1|
          ≤ |p.1 + (g.a : ℝ) + (g.c : ℝ) * p.2.1| + |p.1| := abs_sub _ _
      have hmul : |(g.c : ℝ) * p.2.1| ≤ 2 * (M : ℝ) * (M : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul hc_le2M hp2 (abs_nonneg _) (by positivity)
      linarith
    have to_icc : ∀ k : ℤ, |(k : ℝ)| ≤ (B : ℝ) → k ∈ Set.Icc (-B) B := by
      intro k hk
      rw [abs_le] at hk
      constructor
      · exact Int.cast_le.mp (by push_cast; exact hk.1)
      · exact Int.cast_le.mp hk.2
    exact ⟨to_icc g.a ha_abs, to_icc g.b hb_abs, to_icc g.c hc_abs⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

private theorem heisAction_cocompact (p : ℝ × ℝ × ℝ) :
    ∃ g : Heis3Z,
      (heisAction g p).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (heisAction g p).2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (heisAction g p).2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases p with ⟨x, y, z⟩
  let c : ℤ := -⌊z⌋
  let b : ℤ := -⌊y⌋
  let a : ℤ := -⌊x + (c : ℝ) * y⌋
  refine ⟨⟨a, b, c⟩, ?_, ?_, ?_⟩
  · simp only [heisAction, a, Int.cast_neg]
    have h1 := Int.floor_le (x + (c : ℝ) * y)
    have h2 := Int.lt_floor_add_one (x + (c : ℝ) * y)
    exact ⟨by linarith, by linarith⟩
  · simp only [heisAction, b, Int.cast_neg]
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    exact ⟨by linarith, by linarith⟩
  · simp only [heisAction, c, Int.cast_neg]
    have h1 := Int.floor_le z
    have h2 := Int.lt_floor_add_one z
    exact ⟨by linarith, by linarith⟩

private theorem heisFrame_invariant (g : Heis3Z) (z : ℝ) (a : Fin 3) :
    heisDiff g *ᵥ heisFrameVec z a = heisFrameVec (z + (g.c : ℝ)) a := by
  fin_cases a <;> ext i <;> fin_cases i <;>
    simp [heisDiff, heisFrameVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem heisL_periodic (g : Heis3Z) (z : ℝ) :
    heisL (z + (g.c : ℝ)) = heisL z := by
  unfold heisL
  have harg : 2 * Real.pi * (z + (g.c : ℝ)) = 2 * Real.pi * z + (g.c : ℝ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem g3Frame_periodic (g : Heis3Z) (z : ℝ) :
    g3Frame (z + (g.c : ℝ)) = g3Frame z := by
  unfold g3Frame
  rw [heisL_periodic]

private theorem one_le_heisL (z : ℝ) : 1 ≤ heisL z := by
  unfold heisL
  have h := Real.neg_one_le_cos (2 * Real.pi * z)
  linarith

private theorem heisL_pos (z : ℝ) : 0 < heisL z := by
  linarith [one_le_heisL z]

private theorem heisL_ne_zero (z : ℝ) : heisL z ≠ 0 :=
  ne_of_gt (heisL_pos z)

private theorem hasDerivAt_heisL (z : ℝ) :
    HasDerivAt heisL (-2 * Real.pi * Real.sin (2 * Real.pi * z)) z := by
  unfold heisL
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * z) * (2 * Real.pi)) z :=
    (Real.hasDerivAt_cos (2 * Real.pi * z)).comp z h1
  convert h2.const_add (2 : ℝ) using 1
  ring

private theorem deriv_heisL (z : ℝ) :
    deriv heisL z = -2 * Real.pi * Real.sin (2 * Real.pi * z) :=
  (hasDerivAt_heisL z).deriv

private theorem hasDerivAt_deriv_heisL (z : ℝ) :
    HasDerivAt (deriv heisL) (-4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * z)) z := by
  have hfun : deriv heisL = fun t => -2 * Real.pi * Real.sin (2 * Real.pi * t) := by
    funext t; exact deriv_heisL t
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * z) * (2 * Real.pi)) z :=
    (Real.hasDerivAt_sin (2 * Real.pi * z)).comp z h1
  convert h2.const_mul (-2 * Real.pi) using 1
  ring

private theorem deriv_deriv_heisL (z : ℝ) :
    deriv (deriv heisL) z = -4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * z) :=
  (hasDerivAt_deriv_heisL z).deriv

private theorem deriv_heisL_sq (z : ℝ) :
    deriv (fun t => (heisL t) ^ 2) z = 2 * heisL z * deriv heisL z := by
  have h : HasDerivAt (fun t => (heisL t) ^ 2)
      ((2 : ℕ) * heisL z ^ (2 - 1) * (-2 * Real.pi * Real.sin (2 * Real.pi * z))) z :=
    (hasDerivAt_heisL z).pow 2
  rw [h.deriv, deriv_heisL z]
  norm_num

private theorem isLeviCivita_heisGamma : IsLeviCivitaOnHeisFrame heisGamma := by
  constructor
  · intro z a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [heisGamma, heisBracket]
  · intro z a b c
    have hL : heisL z ≠ 0 := heisL_ne_zero z
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [heisDirDeriv, g3Frame, heisGamma, Fin.sum_univ_three, deriv_heisL_sq]
    all_goals field_simp [hL]; ring

private theorem g3Frame_symm (z : ℝ) (a b : Fin 3) : g3Frame z a b = g3Frame z b a := by
  fin_cases a <;> fin_cases b <;> simp [g3Frame]

private theorem isLeviCivita_unique (Γ : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hΓ : IsLeviCivitaOnHeisFrame Γ) : Γ = heisGamma := by
  have h0 := isLeviCivita_heisGamma
  funext z a b c
  let Δ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun u v w => Γ z u v w - heisGamma z u v w
  let D : Fin 3 → Fin 3 → Fin 3 → ℝ := fun u v w => ∑ d : Fin 3, Δ u v d * g3Frame z d w
  have hsym : ∀ u v w, Δ u v w = Δ v u w := by
    intro u v w
    have h1 := hΓ.1 z u v w
    have h2 := h0.1 z u v w
    simp only [Δ]; linarith
  have hDsym : ∀ u v w, D u v w = D v u w := by
    intro u v w
    simp only [D]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hsym u v d]
  have hDskew : ∀ u v w, D u v w + D u w v = 0 := by
    intro u v w
    have h1 := hΓ.2 z u v w
    have h2 := h0.2 z u v w
    have hsub :
        (∑ d : Fin 3, Γ z u v d * g3Frame z d w + ∑ d : Fin 3, g3Frame z v d * Γ z u w d) -
        (∑ d : Fin 3, heisGamma z u v d * g3Frame z d w +
          ∑ d : Fin 3, g3Frame z v d * heisGamma z u w d) = 0 := by linarith
    have heq : D u v w + D u w v =
        (∑ d : Fin 3, Γ z u v d * g3Frame z d w + ∑ d : Fin 3, g3Frame z v d * Γ z u w d) -
        (∑ d : Fin 3, heisGamma z u v d * g3Frame z d w +
          ∑ d : Fin 3, g3Frame z v d * heisGamma z u w d) := by
      simp only [D, Δ, Fin.sum_univ_three]
      rw [g3Frame_symm z 0 v, g3Frame_symm z 1 v, g3Frame_symm z 2 v]
      ring
    rw [heq, hsub]
  have hDzero : ∀ u v w, D u v w = 0 := by
    intro u v w
    have e1 := hDskew u v w
    have e2 := hDskew v u w
    have e3 := hDskew w u v
    have s1 := hDsym u v w
    have s2 := hDsym u w v
    have s3 := hDsym v w u
    linarith
  have hΔzero : ∀ u v w, Δ u v w = 0 := by
    intro u v w
    have hL : heisL z ≠ 0 := heisL_ne_zero z
    fin_cases w
    · have h := hDzero u v 2
      simpa [D, g3Frame, Fin.sum_univ_three] using h
    · have h := hDzero u v 1
      simp [D, g3Frame, Fin.sum_univ_three] at h
      exact h.resolve_right hL
    · have h := hDzero u v 0
      simpa [D, g3Frame, Fin.sum_univ_three] using h
  have := hΔzero a b c
  simp only [Δ] at this
  linarith

private theorem lieDerivK_g3_eq (z : ℝ) (a b : Fin 3) :
    lieDerivK_g3 z a b = if a = 2 ∧ b = 2 then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [lieDerivK_g3, heisDirDeriv, heisBracket, g3Frame, Fin.sum_univ_three]
  norm_num

private theorem covDeriv_lieK_g3_eq (z : ℝ) (a b c : Fin 3) :
    covDeriv_lieK_g3 z a b c = 0 := by
  have hfun : (fun t => lieDerivK_g3 t b c) = fun _ => if b = 2 ∧ c = 2 then (2 : ℝ) else 0 := by
    funext t; exact lieDerivK_g3_eq t b c
  unfold covDeriv_lieK_g3
  rw [hfun]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [heisDirDeriv, lieDerivK_g3_eq, heisGamma]

private theorem lieDerivK_nabla_eq (z : ℝ) (a b c : Fin 3) :
    lieDerivK_nabla z a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [lieDerivK_nabla, heisDirDeriv, heisBracket, heisGamma, Fin.sum_univ_three]

private theorem heisRiemann_2110 (z : ℝ) :
    heisRiemann z 2 1 1 0 = -(heisL z) * deriv (deriv heisL) z := by
  unfold heisRiemann
  simp only [heisDirDeriv, heisGamma, heisBracket, Fin.sum_univ_three, ite_true]
  simp only [Fin.reduceEq, ite_false, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  have hderiv :
      HasDerivAt (fun t => -(heisL t) * deriv heisL t)
        (-(-2 * Real.pi * Real.sin (2 * Real.pi * z)) * deriv heisL z +
          -(heisL z) * (-4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * z))) z :=
    ((hasDerivAt_heisL z).neg).mul (hasDerivAt_deriv_heisL z)
  have hL : heisL z ≠ 0 := heisL_ne_zero z
  rw [hderiv.deriv, deriv_heisL z, deriv_deriv_heisL z]
  field_simp [hL]
  ring

private theorem heisRiemann_at_zero :
    heisRiemann 0 2 1 1 0 = 12 * Real.pi ^ 2 ∧ heisRiemann 0 2 1 1 0 ≠ 0 := by
  rw [heisRiemann_2110 0, deriv_deriv_heisL 0]
  unfold heisL
  simp only [mul_zero, Real.cos_zero]
  constructor
  · ring
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity

private theorem compactSpace_heisManifold3 : CompactSpace HeisManifold3 := by
  rw [← isCompact_univ_iff]
  let cube : Set (ℝ × ℝ × ℝ) := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hcube : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsurj : (Quotient.mk (MulAction.orbitRel Heis3Z (ℝ × ℝ × ℝ))) '' cube = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine Quotient.inductionOn q fun p => ?_
    obtain ⟨g, h1, h2, h3⟩ := heisAction_cocompact p
    refine ⟨heisAction g p, ⟨h1, h2, h3⟩, ?_⟩
    apply Quotient.sound
    exact ⟨g, rfl⟩
  rw [← hsurj]
  exact hcube.image continuous_quot_mk

private theorem connectedSpace_heisManifold3 : ConnectedSpace HeisManifold3 := by
  have hsurj : Function.Surjective (Quotient.mk (MulAction.orbitRel Heis3Z (ℝ × ℝ × ℝ))) :=
    Quotient.mk_surjective
  exact hsurj.connectedSpace continuous_quot_mk

private theorem compactSpace_heisTorus (n : ℕ) : CompactSpace (HeisTorus n) := by
  have : CompactSpace HeisManifold3 := compactSpace_heisManifold3
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  infer_instance

private theorem connectedSpace_heisTorus (n : ℕ) : ConnectedSpace (HeisTorus n) := by
  have : ConnectedSpace HeisManifold3 := connectedSpace_heisManifold3
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  infer_instance

/-- Diagonalizing change-of-basis matrix `U` for `g₃(z)` satisfying
`Uᵀ * g3Frame z * U = diag(1, 1, -1)`. -/
private noncomputable def g3DiagP (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2;
     0, 1 / heisL z, 0;
     1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)]

/-- Exact inverse of `g3DiagP z`. -/
private noncomputable def g3DiagQ (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2;
     0, heisL z, 0;
     1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)]

private theorem g3DiagP_mul_Q (z : ℝ) : g3DiagP z * g3DiagQ z = 1 := by
  have hL : heisL z ≠ 0 := heisL_ne_zero z
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g3DiagP, g3DiagQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (field_simp [hL, hsq0]; try nlinarith [hsq])

private theorem g3DiagQ_mul_P (z : ℝ) : g3DiagQ z * g3DiagP z = 1 := by
  have hL : heisL z ≠ 0 := heisL_ne_zero z
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g3DiagP, g3DiagQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (field_simp [hL, hsq0]; try nlinarith [hsq])

private theorem g3Diag_congr (z : ℝ) :
    (g3DiagP z)ᵀ * g3Frame z * g3DiagP z = Matrix.diagonal ![1, 1, -1] := by
  have hL : heisL z ≠ 0 := heisL_ne_zero z
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g3DiagP, g3Frame, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;>
    (field_simp [hL, hsq0]; try nlinarith [hsq])

/-- Coordinate permutation matching the signs of `(heisSigma p • diag(1, 1, -1)) ⊕ torusDiagSign p q`
to `signatureDiag p q` when `2 ≤ p`. -/
private def sigEquivGe2 (p q : ℕ) (hq : 1 ≤ q) (h2 : 2 ≤ p) :
    Fin (p + q) ≃ Fin 3 ⊕ Fin (p + q - 3) where
  toFun j :=
    if hj0 : j.val < 2 then Sum.inl ⟨j.val, by omega⟩
    else if hjp : j.val < p then Sum.inr ⟨j.val - 2, by omega⟩
    else if hjpeq : j.val = p then Sum.inl ⟨2, by omega⟩
    else Sum.inr ⟨j.val - 3, by omega⟩
  invFun s :=
    match s with
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨1, by omega⟩
    | Sum.inl ⟨2, _⟩ => ⟨p, by omega⟩
    | Sum.inr i =>
        if hi : i.val < p - 2 then ⟨i.val + 2, by omega⟩
        else ⟨i.val + 3, by omega⟩
  left_inv j := by
    by_cases hj0 : j.val < 2
    · simp only [hj0, ↓reduceDIte]
      have hcases : j.val = 0 ∨ j.val = 1 := by omega
      rcases hcases with h0 | h1
      · ext; simp [h0]
      · ext; simp [h1]
    · by_cases hjp : j.val < p
      · simp only [hj0, hjp, ↓reduceDIte]
        have hlt : j.val - 2 < p - 2 := by omega
        ext; simp [hlt]; omega
      · by_cases hjpeq : j.val = p
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hj0), dite_eq_right_of_eq_false (eq_false hjp),
            dite_eq_left_of_eq_true (eq_true hjpeq)]
          ext; exact hjpeq.symm
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hj0), dite_eq_right_of_eq_false (eq_false hjp),
            dite_eq_right_of_eq_false (eq_false hjpeq)]
          have hnot : ¬ (j.val - 3 < p - 2) := by omega
          ext; simp [hnot]; omega
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp
      · simp
      · have h1 : ¬ (p < 2) := by omega
        simp [h1]
    · by_cases hip : i < p - 2
      · simp only [hip, ↓reduceDIte]
        have h1 : ¬ (i + 2 < 2) := by omega
        have h2' : i + 2 < p := by omega
        simp [h1, h2']
      · simp only [hip, ↓reduceDIte]
        have h1 : ¬ (i + 3 < 2) := by omega
        have h2' : ¬ (i + 3 < p) := by omega
        have h3' : i + 3 ≠ p := by omega
        simp [h1, h2', h3']

/-- Coordinate permutation when `p = 1` and `2 ≤ q`. -/
private def sigEquivEq1 (p q : ℕ) (h3 : 3 ≤ p + q) :
    Fin (p + q) ≃ Fin 3 ⊕ Fin (p + q - 3) where
  toFun j :=
    if hj0 : j.val = 0 then Sum.inl ⟨2, by omega⟩
    else if hj1 : j.val = 1 then Sum.inl ⟨0, by omega⟩
    else if hj2 : j.val = 2 then Sum.inl ⟨1, by omega⟩
    else Sum.inr ⟨j.val - 3, by omega⟩
  invFun s :=
    match s with
    | Sum.inl ⟨0, _⟩ => ⟨1, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨2, by omega⟩
    | Sum.inl ⟨2, _⟩ => ⟨0, by omega⟩
    | Sum.inr i => ⟨i.val + 3, by omega⟩
  left_inv j := by
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte]; ext; exact hj0.symm
    · by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceDIte]; ext; exact hj1.symm
      · by_cases hj2 : j.val = 2
        · simp only [hj2, ↓reduceDIte]; ext; exact hj2.symm
        · simp only [hj0, hj1, hj2, ↓reduceDIte]; ext; simp; omega
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp
    · have h2' : i + 3 ≠ 1 := by omega
      have h3' : i + 3 ≠ 2 := by omega
      simp [h2', h3']

private theorem gProductFrame_signature (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (h3 : 3 ≤ p + q)
    (z : ℝ) :
    ∃ (P : Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin (p + q)) ℝ)
      (Q : Matrix (Fin (p + q)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧
      Pᵀ * gProductFrame p q z * P = signatureDiag p q := by
  let B : Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ :=
    Matrix.fromBlocks (g3DiagP z) 0 0 1
  let Binv : Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ :=
    Matrix.fromBlocks (g3DiagQ z) 0 0 1
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, g3DiagP_mul_Q]
    exact Matrix.fromBlocks_one
  have hBinvB : Binv * B = 1 := by
    dsimp only [B, Binv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, g3DiagQ_mul_P]
    exact Matrix.fromBlocks_one
  let d : (Fin 3 ⊕ Fin (p + q - 3)) → ℝ :=
    Sum.elim (fun a => heisSigma p * (![1, 1, -1] a)) (torusDiagSign p q)
  have hBdiag : Bᵀ * gProductFrame p q z * B = Matrix.diagonal d := by
    dsimp only [B, gProductFrame]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, g3Diag_congr]
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, d, Sum.elim_inl, Sum.inl.injEq]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
    · simp [d, Matrix.diagonal]
    · simp [d, Matrix.diagonal]
    · simp [d, Matrix.diagonal]
  let e : Fin (p + q) ≃ Fin 3 ⊕ Fin (p + q - 3) :=
    if h2 : 2 ≤ p then sigEquivGe2 p q hq h2 else sigEquivEq1 p q h3
  have hd_match : ∀ c : Fin (p + q), d (e c) = if c.val < p then (1 : ℝ) else -1 := by
    intro c
    by_cases h2 : 2 ≤ p
    · have he : e c = sigEquivGe2 p q hq h2 c := by simp [e, h2]
      rw [he]
      dsimp only [sigEquivGe2, Equiv.coe_fn_mk]
      by_cases hc0 : c.val < 2
      · rw [dite_eq_left_of_eq_true (eq_true hc0)]
        have hcp : c.val < p := by omega
        simp only [d, heisSigma, h2, hcp, ↓reduceIte, Sum.elim_inl, one_mul]
        have hcases : c.val = 0 ∨ c.val = 1 := by omega
        rcases hcases with h0 | h1
        · simp [h0]
        · simp [h1]
      · rw [dite_eq_right_of_eq_false (eq_false hc0)]
        by_cases hcp : c.val < p
        · rw [dite_eq_left_of_eq_true (eq_true hcp)]
          have hsub : c.val - 2 < p - 2 := by omega
          simp [d, torusDiagSign, h2, hcp, hsub]
        · rw [dite_eq_right_of_eq_false (eq_false hcp)]
          by_cases hcpeq : c.val = p
          · rw [dite_eq_left_of_eq_true (eq_true hcpeq)]
            simp [d, heisSigma, h2, hcp]
          · rw [dite_eq_right_of_eq_false (eq_false hcpeq)]
            have hsub : ¬ (c.val - 3 < p - 2) := by omega
            simp [d, torusDiagSign, h2, hcp, hsub]
    · have he : e c = sigEquivEq1 p q h3 c := by simp [e, h2]
      rw [he]
      dsimp only [sigEquivEq1, Equiv.coe_fn_mk]
      by_cases hc0 : c.val = 0
      · rw [dite_eq_left_of_eq_true (eq_true hc0)]
        have hcp : c.val < p := by omega
        simp [d, heisSigma, h2, hcp]
      · rw [dite_eq_right_of_eq_false (eq_false hc0)]
        have hcp : ¬ (c.val < p) := by omega
        by_cases hc1 : c.val = 1
        · rw [dite_eq_left_of_eq_true (eq_true hc1)]
          simp [d, heisSigma, h2, hcp]
        · rw [dite_eq_right_of_eq_false (eq_false hc1)]
          by_cases hc2 : c.val = 2
          · rw [dite_eq_left_of_eq_true (eq_true hc2)]
            simp [d, heisSigma, h2, hcp]
          · rw [dite_eq_right_of_eq_false (eq_false hc2)]
            simp [d, torusDiagSign, h2, hcp]
  let P : Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin (p + q)) ℝ := Matrix.of fun r c => B r (e c)
  let Q : Matrix (Fin (p + q)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ := Matrix.of fun c r => Binv (e c) r
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · ext r r'
    change ∑ c : Fin (p + q), B r (e c) * Binv (e c) r' = (1 : Matrix _ _ _) r r'
    rw [Equiv.sum_comp e (fun k => B r k * Binv k r')]
    exact congrFun (congrFun hBBinv r) r'
  · ext c c'
    change ∑ r : Fin 3 ⊕ Fin (p + q - 3), Binv (e c) r * B r (e c') = (1 : Matrix _ _ _) c c'
    have h := congrFun (congrFun hBinvB (e c)) (e c')
    simp only [Matrix.mul_apply] at h
    rw [h]
    simp only [Matrix.one_apply, e.apply_eq_iff_eq]
  · ext c c'
    have hmul : (Pᵀ * gProductFrame p q z * P) c c' =
        (Bᵀ * gProductFrame p q z * B) (e c) (e c') := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    rw [hmul, hBdiag]
    simp only [Matrix.diagonal_apply, e.apply_eq_iff_eq, signatureDiag]
    by_cases hcc : c = c'
    · subst hcc
      simp only [↓reduceIte, hd_match]
    · simp [hcc]

private theorem not_hasConstSectCurvHeis (p : ℕ) (κ : ℝ) :
    ¬ HasConstSectCurvHeis (heisSigma p) κ := by
  intro hconst
  have h1 := hconst 0 1 2 0 1
  have hR1 : heisRiemann 0 1 2 0 1 = 0 := by
    simp [heisRiemann, heisDirDeriv, heisGamma, heisBracket]
  have hg20 : g3Frame 0 2 0 = 1 := by simp [g3Frame]
  have hg10 : g3Frame 0 1 0 = 0 := by simp [g3Frame]
  rw [hR1, hg20, hg10] at h1
  simp only [mul_one, mul_zero, sub_zero, ite_true, Fin.reduceEq, ite_false] at h1
  have hsig : heisSigma p ≠ 0 := by
    unfold heisSigma; split_ifs <;> norm_num
  have hκ : κ = 0 := by
    have : κ * heisSigma p = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hsig
  have h2 := hconst 0 2 1 1 0
  rw [hκ, zero_mul] at h2
  exact heisRiemann_at_zero.2 h2

end Helpers

/-- Proof of **Theorem 1.2** (Heisenberg nilmanifold sharpness model). -/
public theorem theorem_1_2_sharpness : theorem_1_2_sharpness_stmt := by
  refine ⟨heis_commutator, heisAction_free, heisAction_proper, heisAction_cocompact,
    heisFrame_invariant, g3Frame_periodic, one_le_heisL, isLeviCivita_heisGamma,
    isLeviCivita_unique, lieDerivK_g3_eq, ?_, covDeriv_lieK_g3_eq, lieDerivK_nabla_eq,
    heisRiemann_2110, heisRiemann_at_zero, ?_⟩
  · intro z
    rw [lieDerivK_g3_eq]
    norm_num
  · intro p q hp hq h3
    exact ⟨compactSpace_heisTorus (p + q), connectedSpace_heisTorus (p + q),
      gProductFrame_signature p q hp hq h3, not_hasConstSectCurvHeis p⟩

end ProjectiveLO.Proofs

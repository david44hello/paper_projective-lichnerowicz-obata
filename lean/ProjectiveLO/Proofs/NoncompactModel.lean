-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Proposition 1.5 (Noncompact Complete-Flow Warped-Product Model)
-/

namespace ProjectiveLO.Proofs

open scoped Matrix
open ProjectiveLO.NoncompactModel
open ProjectiveLO.Heisenberg
open ProjectiveLO.Paper

section Helpers

private theorem noncompactFlow_denom_pos (t ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < 1 - ρ + ρ * Real.exp t := by
  have h1m : 0 < 1 - ρ := by linarith
  have hexp : 0 < Real.exp t := Real.exp_pos t
  positivity

private theorem noncompactFlow_props (t ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < noncompactFlow t ρ ∧ noncompactFlow t ρ < 1 ∧
    noncompactFlow 0 ρ = ρ ∧
    (∀ s : ℝ, noncompactFlow (s + t) ρ = noncompactFlow s (noncompactFlow t ρ)) ∧
    HasDerivAt (fun u => noncompactFlow u ρ) (warpV (noncompactFlow t ρ)) t := by
  have hD : 0 < 1 - ρ + ρ * Real.exp t := noncompactFlow_denom_pos t ρ h0 h1
  have hD0 : 1 - ρ + ρ * Real.exp t ≠ 0 := ne_of_gt hD
  have hexp : 0 < Real.exp t := Real.exp_pos t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold noncompactFlow
    exact div_pos (mul_pos h0 hexp) hD
  · unfold noncompactFlow
    rw [div_lt_one hD]
    linarith
  · simp [noncompactFlow, Real.exp_zero]
  · intro s
    have hD1 : 1 - ρ + ρ * Real.exp (s + t) ≠ 0 :=
      ne_of_gt (noncompactFlow_denom_pos (s + t) ρ h0 h1)
    have hft0 : 0 < noncompactFlow t ρ := div_pos (mul_pos h0 hexp) hD
    have hft1 : noncompactFlow t ρ < 1 := by
      unfold noncompactFlow; rw [div_lt_one hD]; linarith
    have hD2 : 1 - noncompactFlow t ρ + noncompactFlow t ρ * Real.exp s ≠ 0 :=
      ne_of_gt (noncompactFlow_denom_pos s (noncompactFlow t ρ) hft0 hft1)
    unfold noncompactFlow at hD2 ⊢
    rw [Real.exp_add] at hD1 ⊢
    have hD1' : 1 - ρ + ρ * Real.exp s * Real.exp t ≠ 0 := by
      rwa [← mul_assoc] at hD1
    field_simp [hD0, hD1', hD2]
    ring
  · have hnum : HasDerivAt (fun u => ρ * Real.exp u) (ρ * Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_mul ρ
    have hden : HasDerivAt (fun u => 1 - ρ + ρ * Real.exp u) (ρ * Real.exp t) t := by
      simpa using hnum.const_add (1 - ρ)
    have hdiv := hnum.div hden hD0
    have hval :
        (ρ * Real.exp t * (1 - ρ + ρ * Real.exp t) - ρ * Real.exp t * (ρ * Real.exp t)) /
          (1 - ρ + ρ * Real.exp t) ^ 2 = warpV (noncompactFlow t ρ) := by
      unfold warpV noncompactFlow
      field_simp [hD0]
    rw [← hval]
    exact hdiv

private def warpSigEquiv (p q : ℕ) (hp : 1 ≤ p) :
    Fin (p + q) ≃ Unit ⊕ Fin ((p - 1) + q) where
  toFun j :=
    if hj : j.val = 0 then Sum.inl ()
    else Sum.inr ⟨j.val - 1, by omega⟩
  invFun s :=
    match s with
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr i => ⟨i.val + 1, by omega⟩
  left_inv j := by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]; ext; exact hj.symm
    · simp only [hj, ↓reduceDIte]; ext; simp; omega
  right_inv s := by
    rcases s with ⟨⟩ | ⟨i, hi⟩
    · simp
    · simp

private theorem gWarp_signature (p q : ℕ) (hp : 1 ≤ p) (_hq : 1 ≤ q)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ (P : Matrix (Unit ⊕ Fin ((p - 1) + q)) (Fin (p + q)) ℝ)
      (Q : Matrix (Fin (p + q)) (Unit ⊕ Fin ((p - 1) + q)) ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧
      Pᵀ * gWarp (signatureDiag (p - 1) q) ρ * P = signatureDiag p q := by
  have h1m : 0 < 1 - ρ := by linarith
  have hprod : 0 < ρ * (1 - ρ) := mul_pos h0 h1m
  have hs1 : Real.sqrt (ρ * (1 - ρ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hprod)
  have hs2 : Real.sqrt ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h0)
  have hsq1 : Real.sqrt (ρ * (1 - ρ)) ^ 2 = ρ * (1 - ρ) := Real.sq_sqrt (le_of_lt hprod)
  have hsq2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt (le_of_lt h0)
  let B : Matrix (Unit ⊕ Fin ((p - 1) + q)) (Unit ⊕ Fin ((p - 1) + q)) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => 2 * Real.sqrt (ρ * (1 - ρ))) 0 0
      ((1 / Real.sqrt ρ) • (1 : Matrix (Fin ((p - 1) + q)) (Fin ((p - 1) + q)) ℝ))
  let Binv : Matrix (Unit ⊕ Fin ((p - 1) + q)) (Unit ⊕ Fin ((p - 1) + q)) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => 1 / (2 * Real.sqrt (ρ * (1 - ρ)))) 0 0
      ((Real.sqrt ρ) • (1 : Matrix (Fin ((p - 1) + q)) (Fin ((p - 1) + q)) ℝ))
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [Matrix.fromBlocks_multiply]
    ext r c
    rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
        Fintype.sum_unique, Matrix.of_apply, Matrix.mul_zero, add_zero,
        Matrix.one_apply_eq]
      field_simp [hs1]
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul,
        zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [hs2]
      · simp [hij]
  have hBinvB : Binv * B = 1 := by
    dsimp only [B, Binv]
    rw [Matrix.fromBlocks_multiply]
    ext r c
    rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
        Fintype.sum_unique, Matrix.of_apply, Matrix.mul_zero, add_zero,
        Matrix.one_apply_eq]
      field_simp [hs1]
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul,
        zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [hs2]
      · simp [hij]
  let d : (Unit ⊕ Fin ((p - 1) + q)) → ℝ :=
    Sum.elim (fun _ => 1) (fun i => if i.val < p - 1 then 1 else -1)
  have hBdiag : Bᵀ * gWarp (signatureDiag (p - 1) q) ρ * B = Matrix.diagonal d := by
    dsimp only [B, gWarp]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext r c
    rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, Matrix.diagonal_apply_eq, d, Sum.elim_inl]
      have hne : 4 * ρ * (1 - ρ) ≠ 0 := by positivity
      have hsq' : Real.sqrt (ρ * (1 - ρ)) * Real.sqrt (ρ * (1 - ρ)) = ρ * (1 - ρ) :=
        Real.mul_self_sqrt (le_of_lt hprod)
      field_simp [hne]
      linarith [hsq']
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_apply, smul_eq_mul, signatureDiag, Matrix.diagonal_apply, d, Sum.elim_inr,
        Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hcalc : (1 / Real.sqrt ρ) * (ρ * ((1 / Real.sqrt ρ) *
            (if i.val < p - 1 then (1 : ℝ) else -1))) =
            if i.val < p - 1 then (1 : ℝ) else -1 := by
          field_simp [hs2]
          nlinarith [hsq2]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hcalc
      · simp [hij]
  let e := warpSigEquiv p q hp
  let P : Matrix (Unit ⊕ Fin ((p - 1) + q)) (Fin (p + q)) ℝ := Matrix.of fun r c => B r (e c)
  let Q : Matrix (Fin (p + q)) (Unit ⊕ Fin ((p - 1) + q)) ℝ := Matrix.of fun c r => Binv (e c) r
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · ext r r'
    change ∑ c : Fin (p + q), B r (e c) * Binv (e c) r' = (1 : Matrix _ _ _) r r'
    rw [Equiv.sum_comp e (fun k => B r k * Binv k r')]
    exact congrFun (congrFun hBBinv r) r'
  · ext c c'
    change ∑ r : Unit ⊕ Fin ((p - 1) + q), Binv (e c) r * B r (e c') = (1 : Matrix _ _ _) c c'
    have h := congrFun (congrFun hBinvB (e c)) (e c')
    simp only [Matrix.mul_apply] at h
    rw [h]
    simp only [Matrix.one_apply, e.apply_eq_iff_eq]
  · ext c c'
    have hmul :
        (Pᵀ * gWarp (signatureDiag (p - 1) q) ρ * P) c c' =
          (Bᵀ * gWarp (signatureDiag (p - 1) q) ρ * B) (e c) (e c') := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    rw [hmul, hBdiag]
    simp only [Matrix.diagonal_apply, e.apply_eq_iff_eq, signatureDiag]
    by_cases hcc : c = c'
    · subst hcc
      simp only [↓reduceIte]
      dsimp only [e, warpSigEquiv, Equiv.coe_fn_mk]
      by_cases hc0 : c.val = 0
      · rw [dite_eq_left_of_eq_true (eq_true hc0)]
        have hcp : c.val < p := by omega
        simp [d, hcp]
      · rw [dite_eq_right_of_eq_false (eq_false hc0)]
        have hiff : c.val - 1 < p - 1 ↔ c.val < p := by omega
        simp [d, hiff]
    · simp [hcc]

private theorem hasDerivAt_gWarp_rr (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun r : ℝ => 1 / (4 * r * (1 - r)))
      (-(1 - 2 * ρ) / (4 * ρ ^ 2 * (1 - ρ) ^ 2)) ρ := by
  have hden : 4 * ρ * (1 - ρ) ≠ 0 := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hd : HasDerivAt (fun r : ℝ => 4 * r * (1 - r)) (4 * (1 - 2 * ρ)) ρ := by
    have h1' : HasDerivAt (fun r : ℝ => 4 * r) 4 ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul 4
    have h2' : HasDerivAt (fun r : ℝ => 1 - r) (-1) ρ := by
      simpa using (hasDerivAt_id' ρ).const_sub (1 : ℝ)
    have hmul := h1'.mul h2'
    have hv : 4 * (1 - ρ) + 4 * ρ * -1 = 4 * (1 - 2 * ρ) := by ring
    rwa [hv] at hmul
  have hinv := (hasDerivAt_const ρ (1 : ℝ)).div hd hden
  convert hinv using 1
  field_simp [hden]
  ring

private theorem deriv_gWarp_rr (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    deriv (fun r : ℝ => 1 / (4 * r * (1 - r))) ρ =
      -(1 - 2 * ρ) / (4 * ρ ^ 2 * (1 - ρ) ^ 2) :=
  (hasDerivAt_gWarp_rr ρ h0 h1).deriv

private theorem deriv_warpV (ρ : ℝ) : deriv warpV ρ = 1 - 2 * ρ := by
  unfold warpV
  have h : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 - 2 * ρ) ρ := by
    have h1 := hasDerivAt_id' ρ
    have h2 : HasDerivAt (fun r : ℝ => 1 - r) (-1) ρ := by
      simpa using (hasDerivAt_id' ρ).const_sub (1 : ℝ)
    have hmul := h1.mul h2
    have hv : 1 * (1 - ρ) + ρ * -1 = 1 - 2 * ρ := by ring
    rwa [hv] at hmul
  exact h.deriv

private theorem lieDerivV_gWarp_eval {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (a b : Unit ⊕ Fin m) :
    lieDerivV_gWarp g0 ρ a b =
      match a, b with
      | Sum.inl (), Sum.inl () => (1 - 2 * ρ) / (4 * ρ * (1 - ρ))
      | Sum.inr i, Sum.inr j => ρ * (1 - ρ) * g0 i j
      | _, _ => 0 := by
  have h1m : 0 < 1 - ρ := by linarith
  have hρ0 : ρ ≠ 0 := ne_of_gt h0
  have h1m0 : 1 - ρ ≠ 0 := ne_of_gt h1m
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · simp only [lieDerivV_gWarp, gWarp, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
      warpV, deriv_gWarp_rr ρ h0 h1, deriv_warpV ρ, ↓reduceIte]
    field_simp [hρ0, h1m0]
    ring
  · simp [lieDerivV_gWarp, gWarp]
  · simp [lieDerivV_gWarp, gWarp]
  · simp only [lieDerivV_gWarp, gWarp, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      smul_eq_mul, warpV, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero]
    have hd : deriv (fun r : ℝ => r * g0 i j) ρ = g0 i j := by
      simp
    rw [hd]

private theorem deriv_lieDerivV_gWarp_rr {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    deriv (fun r => lieDerivV_gWarp g0 r (Sum.inl ()) (Sum.inl ())) ρ =
      (-2 * (4 * ρ * (1 - ρ)) - (1 - 2 * ρ) * (4 * (1 - 2 * ρ))) /
        (4 * ρ * (1 - ρ)) ^ 2 := by
  have hev : (fun r => lieDerivV_gWarp g0 r (Sum.inl ()) (Sum.inl ())) =ᶠ[nhds ρ]
      (fun r => (1 - 2 * r) / (4 * r * (1 - r))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with r hr
    exact lieDerivV_gWarp_eval g0 r hr.1 hr.2 (Sum.inl ()) (Sum.inl ())
  rw [hev.deriv_eq]
  have h1m : 0 < 1 - ρ := by linarith
  have hden : 4 * ρ * (1 - ρ) ≠ 0 := by positivity
  have hn : HasDerivAt (fun r : ℝ => 1 - 2 * r) (-2) ρ := by
    have h2 : HasDerivAt (fun r : ℝ => 2 * r) 2 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul 2
    convert (hasDerivAt_const ρ (1 : ℝ)).sub h2 using 1
    ring
  have hd : HasDerivAt (fun r : ℝ => 4 * r * (1 - r)) (4 * (1 - 2 * ρ)) ρ := by
    have h1' : HasDerivAt (fun r : ℝ => 4 * r) 4 ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul 4
    have h2' : HasDerivAt (fun r : ℝ => 1 - r) (-1) ρ := by
      simpa using (hasDerivAt_id' ρ).const_sub (1 : ℝ)
    have hmul := h1'.mul h2'
    have hv : 4 * (1 - ρ) + 4 * ρ * -1 = 4 * (1 - 2 * ρ) := by ring
    rwa [hv] at hmul
  exact (hn.div hd hden).deriv

private theorem deriv_lieDerivV_gWarp_ij {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (i j : Fin m) :
    deriv (fun r => lieDerivV_gWarp g0 r (Sum.inr i) (Sum.inr j)) ρ =
      (1 - 2 * ρ) * g0 i j := by
  have hev : (fun r => lieDerivV_gWarp g0 r (Sum.inr i) (Sum.inr j)) =ᶠ[nhds ρ]
      (fun r => r * (1 - r) * g0 i j) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with r hr
    exact lieDerivV_gWarp_eval g0 r hr.1 hr.2 (Sum.inr i) (Sum.inr j)
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun r : ℝ => r * (1 - r) * g0 i j) ((1 - 2 * ρ) * g0 i j) ρ := by
    have h1' : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 - 2 * ρ) ρ := by
      have ha := hasDerivAt_id' ρ
      have hb : HasDerivAt (fun r : ℝ => 1 - r) (-1) ρ := by
        simpa using (hasDerivAt_id' ρ).const_sub (1 : ℝ)
      have hmul := ha.mul hb
      have hv : 1 * (1 - ρ) + ρ * -1 = 1 - 2 * ρ := by ring
      rwa [hv] at hmul
    exact h1'.mul_const (g0 i j)
  exact h.deriv

private theorem deriv_lieDerivV_gWarp_mixed_lr {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (j : Fin m) :
    deriv (fun r => lieDerivV_gWarp g0 r (Sum.inl ()) (Sum.inr j)) ρ = 0 := by
  have hev : (fun r => lieDerivV_gWarp g0 r (Sum.inl ()) (Sum.inr j)) =ᶠ[nhds ρ] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with r hr
    exact lieDerivV_gWarp_eval g0 r hr.1 hr.2 (Sum.inl ()) (Sum.inr j)
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_lieDerivV_gWarp_mixed_rl {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (i : Fin m) :
    deriv (fun r => lieDerivV_gWarp g0 r (Sum.inr i) (Sum.inl ())) ρ = 0 := by
  have hev : (fun r => lieDerivV_gWarp g0 r (Sum.inr i) (Sum.inl ())) =ᶠ[nhds ρ] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with r hr
    exact lieDerivV_gWarp_eval g0 r hr.1 hr.2 (Sum.inr i) (Sum.inl ())
  rw [hev.deriv_eq, deriv_const]

private theorem covDeriv_lieV_gWarp_eval {m : ℕ} (g0 : Matrix (Fin m) (Fin m) ℝ)
    (hsym : g0ᵀ = g0) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (a b c : Unit ⊕ Fin m) :
    covDeriv_lieV_gWarp g0 ρ a b c =
      match a, b, c with
      | Sum.inl (), Sum.inl (), Sum.inl () => -(1 / (2 * ρ * (1 - ρ)))
      | Sum.inl (), Sum.inr i, Sum.inr j => -(ρ * g0 i j)
      | Sum.inr i, Sum.inl (), Sum.inr j => -((1 / 2 : ℝ) * ρ * g0 i j)
      | Sum.inr i, Sum.inr j, Sum.inl () => -((1 / 2 : ℝ) * ρ * g0 i j)
      | _, _, _ => 0 := by
  have h1m : 0 < 1 - ρ := by linarith
  have hρ0 : ρ ≠ 0 := ne_of_gt h0
  have h1m0 : 1 - ρ ≠ 0 := ne_of_gt h1m
  have hgs : ∀ i j, g0 j i = g0 i j := fun i j => congrFun (congrFun hsym i) j
  unfold covDeriv_lieV_gWarp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> rcases c with ⟨⟩ | k
  · simp only [warpDirDeriv, Fintype.sum_unique, deriv_lieDerivV_gWarp_rr g0 ρ h0 h1,
      lieDerivV_gWarp_eval g0 ρ h0 h1, warpGamma, mul_zero, Finset.sum_const_zero,
      add_zero]
    field_simp [hρ0, h1m0]
    ring
  · simp [warpDirDeriv, deriv_lieDerivV_gWarp_mixed_lr g0 ρ h0 h1,
      lieDerivV_gWarp_eval g0 ρ h0 h1, warpGamma]
  · simp [warpDirDeriv, deriv_lieDerivV_gWarp_mixed_rl g0 ρ h0 h1,
      lieDerivV_gWarp_eval g0 ρ h0 h1, warpGamma]
  · simp only [warpDirDeriv, Fintype.sum_unique, deriv_lieDerivV_gWarp_ij g0 ρ h0 h1,
      lieDerivV_gWarp_eval g0 ρ h0 h1, warpGamma, mul_zero, zero_add]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    field_simp [hρ0]
    ring
  · simp [warpDirDeriv, lieDerivV_gWarp_eval g0 ρ h0 h1, warpGamma]
  · simp only [warpDirDeriv, Fintype.sum_unique, lieDerivV_gWarp_eval g0 ρ h0 h1,
      warpGamma, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hρ0, h1m0]
    ring
  · simp only [warpDirDeriv, Fintype.sum_unique, lieDerivV_gWarp_eval g0 ρ h0 h1,
      warpGamma, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hgs j i]
    field_simp [hρ0, h1m0]
    ring
  · simp [warpDirDeriv, lieDerivV_gWarp_eval g0 ρ h0 h1, warpGamma]

private theorem warp_geometry_block (m : ℕ) (g0 : Matrix (Fin m) (Fin m) ℝ)
    (hsym : g0ᵀ = g0) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ a b c, warpGamma g0 ρ a b c = warpGamma g0 ρ b a c) ∧
    (∀ a b c,
      warpDirDeriv a (fun r => gWarp g0 r b c) ρ =
        ∑ d, warpGamma g0 ρ a b d * gWarp g0 ρ d c +
          ∑ d, gWarp g0 ρ b d * warpGamma g0 ρ a c d) ∧
    (∀ a b c, covDerivWarpA g0 ρ a b c = sinjukovWarpRHS g0 ρ a b c) ∧
    (∀ a b, lieDerivV_gWarp g0 ρ a b =
      -(∑ d, gWarp g0 ρ a d * sinjukovWarpA m ρ d b) - (ρ - 1) * gWarp g0 ρ a b) ∧
    (∀ a b c,
      2 * (∑ d, warpProjTensor a b d * gWarp g0 ρ d c) =
        covDeriv_lieV_gWarp g0 ρ a b c
          + covDeriv_lieV_gWarp g0 ρ b a c
          - covDeriv_lieV_gWarp g0 ρ c a b) ∧
    (warpProjTensor (m := m) (Sum.inl ()) (Sum.inl ()) (Sum.inl ()) ≠ 0) := by
  have h1m : 0 < 1 - ρ := by linarith
  have hρ0 : ρ ≠ 0 := ne_of_gt h0
  have h1m0 : 1 - ρ ≠ 0 := ne_of_gt h1m
  have hgs : ∀ i j, g0 j i = g0 i j := fun i j => congrFun (congrFun hsym i) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> rcases c with ⟨⟩ | k <;>
      simp [warpGamma, hgs]
  · intro a b c
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> rcases c with ⟨⟩ | k
    · simp only [warpDirDeriv, gWarp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique,
        warpGamma, deriv_gWarp_rr ρ h0 h1, mul_zero, Finset.sum_const_zero, add_zero]
      field_simp [hρ0, h1m0]
      ring
    · simp [warpDirDeriv, gWarp, warpGamma]
    · simp [warpDirDeriv, gWarp, warpGamma]
    · simp only [warpDirDeriv, gWarp, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Fintype.sum_unique, warpGamma, mul_zero, zero_add]
      have hd : deriv (fun r : ℝ => r * g0 j k) ρ = g0 j k := by
        simp
      rw [hd]
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      field_simp [hρ0]
      ring
    · simp [warpDirDeriv, gWarp, warpGamma]
    · simp only [warpDirDeriv, gWarp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply, Fintype.sum_unique, warpGamma, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp [hρ0, h1m0]
      ring
    · simp only [warpDirDeriv, gWarp, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply, Fintype.sum_unique, warpGamma, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hgs j i]
      field_simp [hρ0, h1m0]
      ring
    · simp [warpDirDeriv, gWarp, warpGamma]
  · intro a b c
    unfold covDerivWarpA sinjukovWarpRHS
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> rcases c with ⟨⟩ | k
    · simp only [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique, deriv_id'',
        mul_zero, Finset.sum_const_zero, add_zero, ↓reduceIte]
      field_simp [hρ0, h1m0]
      ring
    · simp [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma]
    · simp [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma]
    · simp [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma]
    · simp [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma]
    · simp only [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add, Sum.inr.injEq]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        field_simp [hρ0, h1m0]
        ring
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hki]
    · simp only [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, reduceCtorEq, ↓reduceIte]
      ring
    · simp [warpDirDeriv, sinjukovWarpA, gWarp, warpLambda, warpGamma]
  · intro a b
    rw [lieDerivV_gWarp_eval g0 ρ h0 h1 a b, Fintype.sum_sum_type]
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simp only [gWarp, sinjukovWarpA, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique,
        mul_zero, Finset.sum_const_zero, add_zero]
      field_simp [hρ0, h1m0]
      ring
    · simp [gWarp, sinjukovWarpA]
    · simp [gWarp, sinjukovWarpA]
    · simp only [gWarp, sinjukovWarpA, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, neg_zero, zero_sub]
      ring
  · intro a b c
    rw [Fintype.sum_sum_type, covDeriv_lieV_gWarp_eval g0 hsym ρ h0 h1 a b c,
      covDeriv_lieV_gWarp_eval g0 hsym ρ h0 h1 b a c,
      covDeriv_lieV_gWarp_eval g0 hsym ρ h0 h1 c a b]
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> rcases c with ⟨⟩ | k
    · simp only [warpProjTensor, dRho, gWarp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Matrix.zero_apply, Fintype.sum_unique, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero]
      field_simp [hρ0, h1m0]
      ring
    · simp [warpProjTensor, dRho, gWarp]
    · simp [warpProjTensor, dRho, gWarp]
    · simp only [warpProjTensor, dRho, gWarp, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Fintype.sum_unique, zero_mul,
        mul_zero, zero_add, reduceCtorEq, ↓reduceIte, one_mul, add_zero, Sum.inr.injEq]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [hgs k j]
      ring
    · simp [warpProjTensor, dRho, gWarp]
    · simp only [warpProjTensor, dRho, gWarp, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Fintype.sum_unique, zero_mul,
        mul_zero, zero_add, reduceCtorEq, ↓reduceIte, one_mul, add_zero, Sum.inr.injEq]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [hgs k i]
      ring
    · simp [warpProjTensor, dRho, gWarp, hgs]; ring
    · simp [warpProjTensor, dRho, gWarp]
  · simp [warpProjTensor, dRho]

private theorem warp_curvatures (t : ℝ) (ht0 : 0 < t) (ht1 : t < Real.pi / 2) :
    warpSectCurvMixed t = 1 ∧
    (∀ K_g0 : ℝ, warpSectCurvHoriz K_g0 t = 1 + (K_g0 - 1) / (Real.sin t) ^ 2) := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hsin0 : Real.sin t ≠ 0 := ne_of_gt hsin
  constructor
  · unfold warpSectCurvMixed
    have h1 : deriv Real.sin = Real.cos := by
      funext x; exact (Real.hasDerivAt_sin x).deriv
    rw [h1, (Real.hasDerivAt_cos t).deriv]
    field_simp [hsin0]
  · intro K_g0
    unfold warpSectCurvHoriz
    have hpyth := Real.sin_sq_add_cos_sq t
    field_simp [hsin0]
    linarith

private theorem warp_curvatures_nonconst :
    warpSectCurvHoriz 0 (Real.pi / 4) ≠ warpSectCurvHoriz 0 (Real.pi / 3) ∧
    warpSectCurvHoriz 0 (Real.pi / 4) ≠ 1 := by
  have h4 : warpSectCurvHoriz 0 (Real.pi / 4) = -1 := by
    unfold warpSectCurvHoriz
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq0]
    nlinarith [hsq]
  have h3 : warpSectCurvHoriz 0 (Real.pi / 3) = -(1 / 3 : ℝ) := by
    unfold warpSectCurvHoriz
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq0 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq0]
    nlinarith [hsq]
  rw [h4, h3]
  constructor <;> norm_num

private theorem radial_arc_integral (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ = Real.arcsin (1 - 2 * ε) := by
  let F : ℝ → ℝ := fun ρ => (1 / 2 : ℝ) * Real.arcsin (2 * ρ - 1)
  have hle : ε ≤ 1 - ε := by linarith
  have hderiv : ∀ ρ ∈ Set.uIcc ε (1 - ε), HasDerivAt F (radialArcIntegrand ρ) ρ := by
    intro ρ hρ
    rw [Set.uIcc_of_le hle] at hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hε0 hρ.1
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρ.2 (by linarith)
    have hne1 : 2 * ρ - 1 ≠ -1 := by linarith
    have hne2 : 2 * ρ - 1 ≠ 1 := by linarith
    have hlin : HasDerivAt (fun r : ℝ => 2 * r - 1) 2 ρ := by
      have h2 : HasDerivAt (fun r : ℝ => 2 * r) 2 ρ := by
        simpa using (hasDerivAt_id ρ).const_mul 2
      simpa using h2.sub_const (1 : ℝ)
    have harc := (Real.hasDerivAt_arcsin hne1 hne2).comp ρ hlin
    have hF := harc.const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (1 / Real.sqrt (1 - (2 * ρ - 1) ^ 2) * 2) = radialArcIntegrand ρ := by
      unfold radialArcIntegrand
      have hsq_eq : 1 - (2 * ρ - 1) ^ 2 = 4 * (ρ * (1 - ρ)) := by ring
      rw [hsq_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      have hpos : 0 < Real.sqrt (ρ * (1 - ρ)) :=
        Real.sqrt_pos.mpr (mul_pos hρ0 (by linarith))
      have hne : Real.sqrt (ρ * (1 - ρ)) ≠ 0 := ne_of_gt hpos
      field_simp [hne]
    rw [← hval]
    exact hF
  have hint : IntervalIntegrable radialArcIntegrand MeasureTheory.volume ε (1 - ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hε0 hρ.1
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρ.2 (by linarith)
    have hne : 2 * Real.sqrt (ρ * (1 - ρ)) ≠ 0 := by
      have : 0 < Real.sqrt (ρ * (1 - ρ)) := Real.sqrt_pos.mpr (mul_pos hρ0 (by linarith))
      positivity
    refine ContinuousAt.continuousWithinAt ?_
    unfold radialArcIntegrand
    exact continuousAt_const.div
      (continuousAt_const.mul ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).sqrt))
      hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  have h1 : 2 * (1 - ε) - 1 = 1 - 2 * ε := by ring
  have h2 : 2 * ε - 1 = -(1 - 2 * ε) := by ring
  rw [h1, h2, Real.arcsin_neg]
  ring

private theorem radial_arc_tendsto :
    Filter.Tendsto
      (fun ε : ℝ => ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  have hev : (fun ε : ℝ => ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => Real.arcsin (1 - 2 * ε)) := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ε hε
    exact radial_arc_integral ε hε.1 hε.2
  rw [Filter.tendsto_congr' hev]
  have hcont : Continuous (fun ε : ℝ => Real.arcsin (1 - 2 * ε)) :=
    Real.continuous_arcsin.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hval : Real.arcsin (1 - 2 * (0 : ℝ)) = Real.pi / 2 := by
    simp [Real.arcsin_one]
  rw [← hval]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Helpers

/-- Proof of **Proposition 1.5** (noncompact complete-flow warped-product model). -/
public theorem proposition_1_5_noncompact : proposition_1_5_noncompact_stmt :=
  ⟨noncompactFlow_props, gWarp_signature, warp_geometry_block, warp_curvatures,
    warp_curvatures_nonconst, radial_arc_integral, radial_arc_tendsto⟩

end ProjectiveLO.Proofs

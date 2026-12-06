-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs of Lemma 2.1 (Canonical Quadratic Reduction) and Lemma 3.1 (Spectral Riccati & Bézout)
-/

public section

namespace ProjectiveLO.Proofs

open scoped Matrix
open ProjectiveLO.CoreEngines
open ProjectiveLO.Paper

/-- Proof of Lemma 2.1 (weighted density elimination and canonical quadratic reduction). -/
theorem lemma_2_1_canonical_reduction : lemma_2_1_canonical_reduction_stmt := by
  refine ⟨?_, ?_⟩
  · -- Part 1: weighted density elimination
    intro n H A α β h
    have htr := congrArg Matrix.trace h
    simp only [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hnp1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have htrH : Matrix.trace H / ((n + 1 : ℕ) : ℝ) = -((n : ℝ) * α) - β * Matrix.trace A := by
      have h1 :
          -Matrix.trace H + (n : ℝ) * (Matrix.trace H / ((n + 1 : ℕ) : ℝ)) =
            -(Matrix.trace H / ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hnp1]
        ring
      linarith
    have hH : H = (Matrix.trace H / ((n + 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • A) := by
      have hsub := congrArg (fun M => M - (α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • A)) h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul] at hij ⊢
      linarith
    rw [hH, htrH]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · -- Part 2: canonical quadratic reduction
    intro α β γ δ hβ
    set b : ℝ := δ - α
    set D : ℝ := b ^ 2 + 4 * β * γ
    rcases lt_trichotomy D 0 with hDneg | hDzero | hDpos
    · -- D < 0: Q(u) = u² + 1, betaSign = -1
      set s : ℝ := Real.sqrt (-D)
      have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hsne : s ≠ 0 := ne_of_gt hspos
      have hs2 : s ^ 2 = -D := Real.sq_sqrt (by linarith)
      refine ⟨.plusOne, 2 * β / s, -b / s, -2 / s, div_ne_zero (mul_ne_zero two_ne_zero hβ) hsne, ?_, ?_, ?_⟩
      · exact div_ne_zero (by norm_num) hsne
      · intro t
        simp only [CanonQuad.evalR]
        have hDdef : (δ - α) ^ 2 + 4 * β * γ = -s ^ 2 := by linarith [hs2]
        field_simp [hsne]
        linear_combination -1 * hDdef
      · simp only [CanonQuad.betaSign]
        field_simp [hsne, hβ]
    · -- D = 0: Q(u) = u², betaSign = -1
      refine ⟨.square, 2 * β, -b, -2, mul_ne_zero two_ne_zero hβ, by norm_num, ?_, ?_⟩
      · intro t
        simp only [CanonQuad.evalR]
        have hDdef : (δ - α) ^ 2 + 4 * β * γ = 0 := hDzero
        linear_combination -1 * hDdef
      · simp only [CanonQuad.betaSign]
        field_simp [hβ]
    · -- D > 0: Q(u) = u(1 - u), betaSign = +1
      set s : ℝ := Real.sqrt D
      have hspos : 0 < s := Real.sqrt_pos.mpr hDpos
      have hsne : s ≠ 0 := ne_of_gt hspos
      have hs2 : s ^ 2 = D := Real.sq_sqrt (le_of_lt hDpos)
      refine ⟨.logistic, β / s, 1 / 2 - b / (2 * s), 1 / s,
        div_ne_zero hβ hsne, div_ne_zero one_ne_zero hsne, ?_, ?_⟩
      · intro t
        simp only [CanonQuad.evalR]
        have hDdef : b ^ 2 + 4 * β * γ = s ^ 2 := by linarith [hs2]
        field_simp [hsne]
        linear_combination hDdef
      · simp only [CanonQuad.betaSign]
        field_simp [hsne, hβ]

private lemma no_global_plusOne_real (ρ : ℝ → ℝ)
    (hode : ∀ t : ℝ, HasDerivAt ρ (ρ t ^ 2 + 1) t) : False := by
  set g : ℝ → ℝ := fun t => Real.arctan (ρ t) - t
  have hgderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.arctan (ρ s)) ((1 / (1 + ρ t ^ 2)) * (ρ t ^ 2 + 1)) t :=
      (Real.hasDerivAt_arctan (ρ t)).comp t (hode t)
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hpos : 1 + ρ t ^ 2 ≠ 0 := by positivity
    have hval : (1 / (1 + ρ t ^ 2)) * (ρ t ^ 2 + 1) - 1 = 0 := by
      field_simp [hpos]
      ring
    exact (h1.fun_sub h2).congr_deriv hval
  have hconst : ∀ t : ℝ, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hgderiv s).differentiableAt)
      (fun s => (hgderiv s).deriv) t 0
  have hat : Real.arctan (ρ (Real.pi - Real.arctan (ρ 0))) = Real.pi := by
    have := hconst (Real.pi - Real.arctan (ρ 0))
    dsimp [g] at this
    linarith
  have hlt : Real.arctan (ρ (Real.pi - Real.arctan (ρ 0))) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  linarith [Real.pi_pos]

private lemma no_nonconst_square_real (ρ : ℝ → ℝ)
    (hode : ∀ t : ℝ, HasDerivAt ρ (ρ t ^ 2) t)
    (hnc : ∃ t₁ t₂ : ℝ, ρ t₁ ≠ ρ t₂) : False := by
  have hmono : Monotone ρ :=
    monotone_of_deriv_nonneg (fun t => (hode t).differentiableAt) fun t => by
      rw [(hode t).deriv]
      exact sq_nonneg (ρ t)
  have hex : ∃ t0 : ℝ, ρ t0 ≠ 0 := by
    rcases hnc with ⟨t₁, t₂, hne⟩
    by_cases h1 : ρ t₁ = 0
    · exact ⟨t₂, fun h2 => hne (by rw [h1, h2])⟩
    · exact ⟨t₁, h1⟩
  rcases hex with ⟨t0, ht0⟩
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · -- ρ t0 < 0 ⇒ ρ t ≤ ρ t0 < 0 for all t ≤ t0
    set t1 : ℝ := t0 + (ρ t0)⁻¹
    have ht1_lt : t1 < t0 := by
      have : (ρ t0)⁻¹ < 0 := inv_lt_zero.mpr hneg
      linarith
    have hne_Icc : ∀ t ∈ Set.Icc t1 t0, ρ t ≠ 0 := by
      intro t ht
      have hle : ρ t ≤ ρ t0 := hmono ht.2
      linarith
    set g : ℝ → ℝ := fun t => -(ρ t)⁻¹ - t
    have hgderiv : ∀ t ∈ Set.Icc t1 t0, HasDerivAt g 0 t := by
      intro t ht
      have hne : ρ t ≠ 0 := hne_Icc t ht
      have h1 : HasDerivAt (fun s => (ρ s)⁻¹) (-(ρ t ^ 2) / (ρ t) ^ 2) t :=
        (hode t).inv hne
      have h2 : HasDerivAt (fun s => -(ρ s)⁻¹) (-(-(ρ t ^ 2) / (ρ t) ^ 2)) t := h1.neg
      have h3 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hval : -(-(ρ t ^ 2) / (ρ t) ^ 2) - 1 = 0 := by
        field_simp [hne]
        ring
      exact (h2.fun_sub h3).congr_deriv hval
    have heq : g t0 = g t1 := by
      have hcont : ContinuousOn g (Set.Icc t1 t0) := fun t ht =>
        (hgderiv t ht).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Set.Ioo t1 t0) := fun t ht =>
        (hgderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g ht1_lt hcont hdiff
      have hder : deriv g c = 0 := (hgderiv c (Set.Ioo_subset_Icc_self hc)).deriv
      rw [hder] at hmv
      have hsub : t0 - t1 ≠ 0 := by linarith
      have : g t0 - g t1 = 0 := (div_eq_zero_iff.mp hmv.symm).resolve_right hsub
      linarith
    have hinv0 : (ρ t1)⁻¹ = 0 := by
      dsimp [g, t1] at heq
      linarith
    have hne1 : ρ t1 ≠ 0 := hne_Icc t1 ⟨le_rfl, le_of_lt ht1_lt⟩
    exact absurd (inv_eq_zero.mp hinv0) hne1
  · -- ρ t0 > 0 ⇒ ρ t ≥ ρ t0 > 0 for all t ≥ t0
    set t1 : ℝ := t0 + (ρ t0)⁻¹
    have ht0_lt : t0 < t1 := by
      have : 0 < (ρ t0)⁻¹ := inv_pos.mpr hpos
      linarith
    have hne_Icc : ∀ t ∈ Set.Icc t0 t1, ρ t ≠ 0 := by
      intro t ht
      have hge : ρ t0 ≤ ρ t := hmono ht.1
      linarith
    set g : ℝ → ℝ := fun t => -(ρ t)⁻¹ - t
    have hgderiv : ∀ t ∈ Set.Icc t0 t1, HasDerivAt g 0 t := by
      intro t ht
      have hne : ρ t ≠ 0 := hne_Icc t ht
      have h1 : HasDerivAt (fun s => (ρ s)⁻¹) (-(ρ t ^ 2) / (ρ t) ^ 2) t :=
        (hode t).inv hne
      have h2 : HasDerivAt (fun s => -(ρ s)⁻¹) (-(-(ρ t ^ 2) / (ρ t) ^ 2)) t := h1.neg
      have h3 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hval : -(-(ρ t ^ 2) / (ρ t) ^ 2) - 1 = 0 := by
        field_simp [hne]
        ring
      exact (h2.fun_sub h3).congr_deriv hval
    have heq : g t1 = g t0 := by
      have hcont : ContinuousOn g (Set.Icc t0 t1) := fun t ht =>
        (hgderiv t ht).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Set.Ioo t0 t1) := fun t ht =>
        (hgderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g ht0_lt hcont hdiff
      have hder : deriv g c = 0 := (hgderiv c (Set.Ioo_subset_Icc_self hc)).deriv
      rw [hder] at hmv
      have hsub : t1 - t0 ≠ 0 := by linarith
      have : g t1 - g t0 = 0 := (div_eq_zero_iff.mp hmv.symm).resolve_right hsub
      linarith
    have hinv0 : (ρ t1)⁻¹ = 0 := by
      dsimp [g, t1] at heq
      linarith
    have hne1 : ρ t1 ≠ 0 := hne_Icc t1 ⟨le_of_lt ht0_lt, le_rfl⟩
    exact absurd (inv_eq_zero.mp hinv0) hne1

private lemma logistic_bdd_nonneg (ρ : ℝ → ℝ)
    (hode : ∀ t : ℝ, HasDerivAt ρ (ρ t * (1 - ρ t)) t)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |ρ t| ≤ B) :
    ∀ t : ℝ, 0 ≤ ρ t := by
  rcases hbdd with ⟨B, hB⟩
  set f : ℝ → ℝ := fun t => ρ t * Real.exp (-t)
  have hfderiv : ∀ t : ℝ, HasDerivAt f (-(ρ t ^ 2 * Real.exp (-t))) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hmul := (hode t).fun_mul hexp
    have hval :
        ρ t * (1 - ρ t) * Real.exp (-t) + ρ t * (Real.exp (-t) * (-1)) =
          -(ρ t ^ 2 * Real.exp (-t)) := by ring
    exact hmul.congr_deriv hval
  have hanti : Antitone f :=
    antitone_of_deriv_nonpos (fun t => (hfderiv t).differentiableAt) fun t => by
      rw [(hfderiv t).deriv]
      have : 0 ≤ ρ t ^ 2 * Real.exp (-t) := by positivity
      linarith
  intro t0
  by_contra hlt
  push Not at hlt
  set c : ℝ := -ρ t0
  have hcpos : 0 < c := by linarith
  set T : ℝ := max t0 (t0 + (|B| + 1) / c)
  have hTge : t0 ≤ T := le_max_left _ _
  have hfT : f T ≤ f t0 := hanti hTge
  have hρT : ρ T ≤ ρ t0 * Real.exp (T - t0) := by
    have hpos : 0 < Real.exp T := Real.exp_pos T
    have h1 : ρ T * Real.exp (-T) * Real.exp T ≤ ρ t0 * Real.exp (-t0) * Real.exp T :=
      mul_le_mul_of_nonneg_right hfT (le_of_lt hpos)
    have hlhs : ρ T * Real.exp (-T) * Real.exp T = ρ T := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hrhs : ρ t0 * Real.exp (-t0) * Real.exp T = ρ t0 * Real.exp (T - t0) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    linarith
  have hexp_ge : 1 + (T - t0) ≤ Real.exp (T - t0) := by
    linarith [Real.add_one_le_exp (T - t0)]
  have hTdiff : (|B| + 1) / c ≤ T - t0 := by
    have : t0 + (|B| + 1) / c ≤ T := le_max_right _ _
    linarith
  have hprod : |B| + 1 ≤ c * Real.exp (T - t0) := by
    have h1 : (|B| + 1) / c ≤ Real.exp (T - t0) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)
    have h3 : c * ((|B| + 1) / c) = |B| + 1 := mul_div_cancel₀ _ (ne_of_gt hcpos)
    linarith
  have hnegT : ρ T ≤ -(|B| + 1) := by
    have : ρ t0 * Real.exp (T - t0) = -(c * Real.exp (T - t0)) := by dsimp [c]; ring
    linarith
  have hbdT := hB T
  have h1 : -ρ T ≤ |ρ T| := neg_le_abs (ρ T)
  have h2 : B ≤ |B| := le_abs_self B
  linarith

private lemma logistic_bdd_in_unit (ρ : ℝ → ℝ)
    (hode : ∀ t : ℝ, HasDerivAt ρ (ρ t * (1 - ρ t)) t)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |ρ t| ≤ B) :
    ∀ t : ℝ, 0 ≤ ρ t ∧ ρ t ≤ 1 := by
  have h0 : ∀ t : ℝ, 0 ≤ ρ t := logistic_bdd_nonneg ρ hode hbdd
  set η : ℝ → ℝ := fun t => 1 - ρ (-t)
  have hηode : ∀ t : ℝ, HasDerivAt η (η t * (1 - η t)) t := by
    intro t
    have hcomp : HasDerivAt (fun s => ρ (-s)) ((ρ (-t) * (1 - ρ (-t))) * (-1)) t :=
      (hode (-t)).comp t (hasDerivAt_neg t)
    have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub hcomp
    have hval : 0 - ρ (-t) * (1 - ρ (-t)) * -1 = η t * (1 - η t) := by
      dsimp [η]; ring
    exact hsub.congr_deriv hval
  have hηbdd : ∃ B : ℝ, ∀ t : ℝ, |η t| ≤ B := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨|B| + 1, fun t => ?_⟩
    have h1 := hB (-t)
    have h2 : |1 - ρ (-t)| ≤ |1| + |ρ (-t)| := abs_sub 1 (ρ (-t))
    have h3 : B ≤ |B| := le_abs_self B
    simp only [abs_one] at h2
    dsimp [η]
    linarith
  have h1 : ∀ t : ℝ, 0 ≤ η t := logistic_bdd_nonneg η hηode hηbdd
  intro t
  refine ⟨h0 t, ?_⟩
  have := h1 (-t)
  dsimp [η] at this
  simp only [neg_neg] at this
  linarith

/-- Proof of Lemma 3.1 (spectral Riccati ODE lock, complex `t² + 1` orbit, trace-projector
derivation identity, and Bézout vanishing of real generalized eigenvectors). -/
theorem lemma_3_1_spectral_riccati_and_bezout :
    lemma_3_1_spectral_riccati_and_bezout_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Global bounded Riccati lock for non-constant real trajectory
    intro Q ρ hode hnc hbdd
    cases Q with
    | plusOne =>
      exfalso
      exact no_global_plusOne_real ρ (by simpa [CanonQuad.evalR] using hode)
    | square =>
      exfalso
      exact no_nonconst_square_real ρ (by simpa [CanonQuad.evalR] using hode) hnc
    | logistic =>
      exact ⟨rfl, logistic_bdd_in_unit ρ (by simpa [CanonQuad.evalR] using hode) hbdd⟩
  · -- 2. Every bounded logistic trajectory stays in [0, 1]
    intro ρ hode hbdd
    exact logistic_bdd_in_unit ρ (by simpa [CanonQuad.evalR] using hode) hbdd
  · -- 3. Complex Q = t² + 1 non-real orbit reaches Im > 1
    intro ρ0 him hneI
    have hden0 : ρ0 + Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    set u0 : ℂ := (ρ0 - Complex.I) / (ρ0 + Complex.I)
    have hu0_ne : u0 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hneI) hden0
    have hnorm_lt : ‖u0‖ < 1 := by
      have hns : Complex.normSq (ρ0 - Complex.I) < Complex.normSq (ρ0 + Complex.I) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im, sub_zero, add_zero]
        nlinarith
      have hpos : 0 < Complex.normSq (ρ0 + Complex.I) := Complex.normSq_pos.mpr hden0
      have hsq : ‖u0‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, map_div₀]
        exact (div_lt_one hpos).mpr hns
      nlinarith [norm_nonneg u0]
    have hnorm_pos : 0 < ‖u0‖ := norm_pos_iff.mpr hu0_ne
    set u : ℝ → ℂ := fun t => u0 * Complex.exp (2 * Complex.I * (t : ℂ))
    have hu_norm : ∀ t : ℝ, ‖u t‖ = ‖u0‖ := by
      intro t
      dsimp [u]
      rw [norm_mul]
      have hexp : ‖Complex.exp (2 * Complex.I * (t : ℂ))‖ = 1 := by
        have : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    have h1sub_ne : ∀ t : ℝ, 1 - u t ≠ 0 := by
      intro t h0
      have : u t = 1 := by
        have := sub_eq_zero.mp h0
        exact this.symm
      have hn := hu_norm t
      rw [this, norm_one] at hn
      linarith
    set ρ : ℝ → ℂ := fun t => Complex.I * (1 + u t) / (1 - u t)
    set t0 : ℝ := -(Complex.arg u0) / 2
    refine ⟨ρ, t0, ?_, ?_, ?_⟩
    · -- ρ 0 = ρ0
      have hu_zero : u 0 = u0 := by simp [u]
      dsimp [ρ]
      rw [hu_zero]
      dsimp [u0]
      have h1u : 1 - (ρ0 - Complex.I) / (ρ0 + Complex.I) = 2 * Complex.I / (ρ0 + Complex.I) := by
        field_simp [hden0]
        ring
      have h1u_ne : 1 - (ρ0 - Complex.I) / (ρ0 + Complex.I) ≠ 0 := by
        simpa [u0, hu_zero] using h1sub_ne 0
      field_simp [hden0, h1u_ne]
      ring_nf
    · -- HasDerivAt ρ (ρ t ^ 2 + 1) t
      intro t
      have hlin : HasDerivAt (fun s : ℝ => 2 * Complex.I * (s : ℂ)) (2 * Complex.I) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using h1.const_mul (2 * Complex.I)
      have hu_der : HasDerivAt u (2 * Complex.I * u t) t := by
        have h1 : HasDerivAt (fun s : ℝ => Complex.exp (2 * Complex.I * (s : ℂ)))
            (Complex.exp (2 * Complex.I * (t : ℂ)) * (2 * Complex.I)) t :=
          (Complex.hasDerivAt_exp _).comp t hlin
        have h2 := h1.const_mul u0
        have hval : u0 * (Complex.exp (2 * Complex.I * (t : ℂ)) * (2 * Complex.I)) =
            2 * Complex.I * u t := by dsimp [u]; ring
        simpa [u, hval] using h2
      have hnum : HasDerivAt (fun s : ℝ => Complex.I * (1 + u s))
          (Complex.I * (2 * Complex.I * u t)) t :=
        (((hasDerivAt_const t (1 : ℂ)).fun_add hu_der).const_mul Complex.I).congr_deriv (by ring)
      have hden : HasDerivAt (fun s : ℝ => 1 - u s) (-(2 * Complex.I * u t)) t :=
        ((hasDerivAt_const t (1 : ℂ)).fun_sub hu_der).congr_deriv (by ring)
      have hdiv := hnum.fun_div hden (h1sub_ne t)
      have hval :
          (Complex.I * (2 * Complex.I * u t) * (1 - u t) -
            Complex.I * (1 + u t) * -(2 * Complex.I * u t)) / (1 - u t) ^ 2 =
          CanonQuad.plusOne.evalC (ρ t) := by
        dsimp [CanonQuad.evalC, ρ]
        have hne := h1sub_ne t
        field_simp [hne]
        ring_nf
        simp only [Complex.I_sq]
        ring
      exact hdiv.congr_deriv hval
    · -- 1 < (ρ t0).im
      have hu_t0 : u t0 = (‖u0‖ : ℂ) := by
        dsimp [u, t0]
        have hpolar := Complex.norm_mul_exp_arg_mul_I u0
        have hexp : 2 * Complex.I * ((-Complex.arg u0 / 2 : ℝ) : ℂ) =
            -((Complex.arg u0 : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hexp]
        calc u0 * Complex.exp (-(↑u0.arg * Complex.I))
            = (↑‖u0‖ * Complex.exp (↑u0.arg * Complex.I)) *
                Complex.exp (-(↑u0.arg * Complex.I)) := by rw [hpolar]
          _ = ↑‖u0‖ * (Complex.exp (↑u0.arg * Complex.I) *
                Complex.exp (-(↑u0.arg * Complex.I))) := mul_assoc _ _ _
          _ = ↑‖u0‖ * Complex.exp (↑u0.arg * Complex.I + -(↑u0.arg * Complex.I)) := by
                rw [← Complex.exp_add]
          _ = ↑‖u0‖ := by rw [add_neg_cancel, Complex.exp_zero, mul_one]
      have hρ_t0 : ρ t0 = Complex.I * (((1 + ‖u0‖) / (1 - ‖u0‖) : ℝ) : ℂ) := by
        dsimp [ρ]
        rw [hu_t0]
        have hne : (1 : ℝ) - ‖u0‖ ≠ 0 := by linarith
        push_cast
        ring
      rw [hρ_t0]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      have hden_pos : 0 < 1 - ‖u0‖ := by linarith
      exact (one_lt_div hden_pos).mpr (by linarith)
  · -- 4. Trace-projector derivation identity tr(DP * A) = 0
    intro n P A DP hP hPA hDP
    have hPDP : P * DP * P = 0 := by
      have h1 : P * DP * P = P * (P * DP + DP * P) * P := by
        conv_lhs => rw [hDP]
      have h2 : P * (P * DP + DP * P) * P = P * DP * P + P * DP * P := by
        calc P * (P * DP + DP * P) * P
            = (P * P) * DP * P + P * DP * (P * P) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = P * DP * P + P * DP * P := by rw [hP]
      rw [h2] at h1
      have h2 := congrArg (fun M => M - P * DP * P) h1
      simpa using h2.symm
    have ht1 : Matrix.trace (P * DP * A) = 0 := by
      calc Matrix.trace (P * DP * A)
          = Matrix.trace ((P * P) * DP * A) := by rw [hP]
        _ = Matrix.trace (P * (P * DP * A)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace ((P * DP * A) * P) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (P * DP * (A * P)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (P * DP * (P * A)) := by rw [hPA]
        _ = Matrix.trace ((P * DP * P) * A) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPDP, Matrix.zero_mul, Matrix.trace_zero]
    have ht2 : Matrix.trace (DP * P * A) = 0 := by
      calc Matrix.trace (DP * P * A)
          = Matrix.trace (DP * (P * P) * A) := by rw [hP]
        _ = Matrix.trace (DP * P * (P * A)) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (DP * P * (A * P)) := by rw [hPA]
        _ = Matrix.trace ((DP * P * A) * P) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (P * (DP * P * A)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((P * DP * P) * A) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPDP, Matrix.zero_mul, Matrix.trace_zero]
    calc Matrix.trace (DP * A)
        = Matrix.trace ((P * DP + DP * P) * A) := by conv_lhs => rw [hDP]
      _ = Matrix.trace (P * DP * A) + Matrix.trace (DP * P * A) := by
            rw [Matrix.add_mul, Matrix.trace_add]
      _ = 0 := by rw [ht1, ht2, add_zero]
  · -- 5. Bézout real-eigenvector vanishing
    intro n k A lam u him _hk hu
    set AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
    set uC : Fin n → ℂ := fun i => (u i : ℂ)
    set lamBar : ℂ := starRingEnd ℂ lam
    have hconj_mat : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        ∀ m : ℕ, (M.map (starRingEnd ℂ)) ^ m = (M ^ m).map (starRingEnd ℂ) := by
      intro M m
      induction m with
      | zero =>
        ext i j
        by_cases hij : i = j <;> simp [hij]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        ext i j
        simp [Matrix.mul_apply, map_sum, map_mul]
    have hAC_conj : AC.map (starRingEnd ℂ) = AC := by
      ext i j
      simp [AC]
    have hshift_conj :
        (AC - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ) =
          AC - lamBar • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [AC, lamBar, hij]
    have hu_bar : (AC - lamBar • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k *ᵥ uC = 0 := by
      rw [← hshift_conj, hconj_mat]
      ext i
      have hi := congrFun hu i
      have hmap := congrArg (starRingEnd ℂ) hi
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply] at hmap ⊢
      simpa [uC] using hmap
    have hne : lam ≠ lamBar := by
      intro heq
      have := congrArg Complex.im heq
      simp [lamBar] at this
      exact him (by linarith)
    have hcop1 : IsCoprime (Polynomial.X - Polynomial.C lam)
        (Polynomial.X - Polynomial.C lamBar) := by
      refine ⟨Polynomial.C (lamBar - lam)⁻¹, -Polynomial.C (lamBar - lam)⁻¹, ?_⟩
      have hsub : lamBar - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h1 :
          Polynomial.C (lamBar - lam)⁻¹ * (Polynomial.X - Polynomial.C lam) +
            -Polynomial.C (lamBar - lam)⁻¹ * (Polynomial.X - Polynomial.C lamBar) =
          Polynomial.C ((lamBar - lam)⁻¹ * (lamBar - lam)) := by
        rw [map_mul, map_sub]
        ring
      rw [h1, inv_mul_cancel₀ hsub, map_one]
    have hcopk : IsCoprime ((Polynomial.X - Polynomial.C lam) ^ k)
        ((Polynomial.X - Polynomial.C lamBar) ^ k) :=
      (hcop1.pow_left).pow_right
    rcases hcopk with ⟨p, q, hpq⟩
    have haev := congrArg (Polynomial.aeval AC) hpq
    simp only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at haev
    have huC0 : uC = 0 := by
      calc uC = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ uC := (Matrix.one_mulVec uC).symm
        _ = (Polynomial.aeval AC p * (AC - lam • 1) ^ k +
              Polynomial.aeval AC q * (AC - lamBar • 1) ^ k) *ᵥ uC := by rw [haev]
        _ = Polynomial.aeval AC p *ᵥ ((AC - lam • 1) ^ k *ᵥ uC) +
              Polynomial.aeval AC q *ᵥ ((AC - lamBar • 1) ^ k *ᵥ uC) := by
            rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu, hu_bar, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    ext i
    have := congrFun huC0 i
    exact Complex.ofReal_eq_zero.mp this

end ProjectiveLO.Proofs

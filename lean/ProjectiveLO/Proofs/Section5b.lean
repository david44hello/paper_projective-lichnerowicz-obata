-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Section 5.2 (`r_max = 1` Volume Lock, Canonical Jordan Commutator, Möbius Flow, and Gallot--Tanno)
-/

public section

namespace ProjectiveLO.Proofs

open scoped Matrix
open ProjectiveLO.VSIBlock
open ProjectiveLO.CoreEngines
open ProjectiveLO.Paper

private lemma nilpOpReal_pow_apply (k : ℕ) :
    ∀ (m : ℕ) (i j : Fin k),
      ((nilpOpReal k) ^ m) i j = if j.val = i.val + m then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro i j
    simp only [pow_zero, add_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hval : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
      simp [h, hval]
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have hsum :
        ∑ l : Fin k, ((nilpOpReal k) ^ m) i l * nilpOpReal k l j =
        ∑ l : Fin k, (if l.val = i.val + m ∧ j.val = l.val + 1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih i l]
      dsimp [nilpOpReal, nilpMat]
      split_ifs <;> simp_all
    rw [hsum]
    by_cases h : j.val = i.val + (m + 1)
    · rw [ite_eq_left_iff.mpr (fun hc => absurd h hc)]
      have hlt : i.val + m < k := by omega
      rw [Finset.sum_eq_single ⟨i.val + m, hlt⟩]
      · have h2 : j.val = (i.val + m) + 1 := by omega
        simp [h2]
      · intro l _ hne
        have hl : l.val ≠ i.val + m := fun hv => hne (Fin.ext hv)
        exact ite_eq_right_iff.mpr (fun hc => absurd hc.1 hl)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
      refine Finset.sum_eq_zero fun l _ => ?_
      exact ite_eq_right_iff.mpr (by omega)

private lemma wedge_e0_e1_apply (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (i j : Fin k) :
    wedgeBivector (ε • Matrix.of (h1Mat k)) (basisVec k 0) (basisVec k 1) i j =
      if i.val = 1 ∧ j.val = k - 1 then ε
      else if i.val = 0 ∧ j.val = k - 2 then -ε
      else 0 := by
  unfold wedgeBivector
  have hsum0 : ∑ l : Fin k, (ε • Matrix.of (h1Mat k)) l j * basisVec k 0 l =
      if j.val = k - 1 then ε else 0 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h1Mat, basisVec, ↓reduceIte,
        mul_one, zero_add]
      by_cases hj : j.val = k - 1
      · have h1 : k - 1 + 1 = k := by omega
        simp [hj, h1]
      · have h1 : j.val + 1 ≠ k := by omega
        simp [hj, h1]
    · intro l _ hne
      have hl : l.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [basisVec, hl]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsum1 : ∑ l : Fin k, (ε • Matrix.of (h1Mat k)) l j * basisVec k 1 l =
      if j.val = k - 2 then ε else 0 := by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h1Mat, basisVec, ↓reduceIte,
        mul_one]
      by_cases hj : j.val = k - 2
      · have h1 : 1 + (k - 2) + 1 = k := by omega
        simp [hj, h1]
      · have h1 : 1 + j.val + 1 ≠ k := by omega
        simp [hj, h1]
    · intro l _ hne
      have hl : l.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [basisVec, hl]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum0, hsum1]
  unfold basisVec
  split_ifs <;> simp_all

private lemma matComm_poly_shift {k : ℕ} (X N : Matrix (Fin k) (Fin k) ℝ)
    (hm2 : ∀ m : ℕ, 2 ≤ m → matComm X (N ^ m) = 0) (c0 : ℝ) (P : Polynomial ℝ) :
    matComm X (evalPolyMat P (c0 • (1 : Matrix (Fin k) (Fin k) ℝ) + N)) =
      (P.derivative.eval c0) • matComm X N := by
  have hcomm_add : ∀ A B : Matrix (Fin k) (Fin k) ℝ,
      matComm X (A + B) = matComm X A + matComm X B := by
    intro A B; unfold matComm; rw [Matrix.mul_add, Matrix.add_mul]; abel
  have hcomm_smul : ∀ (a : ℝ) (A : Matrix (Fin k) (Fin k) ℝ),
      matComm X (a • A) = a • matComm X A := by
    intro a A; unfold matComm; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hcomm_one : matComm X (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
    unfold matComm; simp
  have hpow : ∀ d : ℕ,
      matComm X ((c0 • (1 : Matrix (Fin k) (Fin k) ℝ) + N) ^ d) =
        ((d : ℝ) * c0 ^ (d - 1)) • matComm X N := by
    intro d
    have hcomm_c0N : Commute (c0 • (1 : Matrix (Fin k) (Fin k) ℝ)) N := by
      unfold Commute SemiconjBy
      simp
    rw [hcomm_c0N.add_pow]
    have hsum_comm : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin k) (Fin k) ℝ),
        matComm X (∑ j ∈ s, f j) = ∑ j ∈ s, matComm X (f j) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp [matComm]
      | cons a s ha ih => simp only [Finset.sum_cons, hcomm_add, ih]
    rw [hsum_comm]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        matComm X ((c0 • (1 : Matrix (Fin k) (Fin k) ℝ)) ^ j * N ^ (d - j) *
            ((Nat.choose d j : ℕ) : Matrix (Fin k) (Fin k) ℝ)) =
          if j = d - 1 ∧ 1 ≤ d then ((d : ℝ) * c0 ^ (d - 1)) • matComm X N else 0 := by
      intro j hj
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrew :
          (c0 • (1 : Matrix (Fin k) (Fin k) ℝ)) ^ j * N ^ (d - j) *
            ((Nat.choose d j : ℕ) : Matrix (Fin k) (Fin k) ℝ) =
          ((Nat.choose d j : ℝ) * c0 ^ j) • (N ^ (d - j)) := by
        rw [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
        have hnat : ((Nat.choose d j : ℕ) : Matrix (Fin k) (Fin k) ℝ) =
            ((Nat.choose d j : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
          rw [← Nat.smul_one_eq_cast, Nat.cast_smul_eq_nsmul]
        rw [hnat, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
      rw [hrew, hcomm_smul]
      by_cases hd0 : d = 0
      · subst hd0
        have hj0 : j = 0 := by omega
        subst hj0
        simp [hcomm_one]
      · by_cases hdj : d - j = 0
        · have : ¬ (j = d - 1 ∧ 1 ≤ d) := by omega
          rw [hdj, pow_zero, hcomm_one, smul_zero, ite_eq_right_iff.mpr (fun hc => absurd hc this)]
        · by_cases hdj1 : d - j = 1
          · have hjeq : j = d - 1 := by omega
            have hd1 : 1 ≤ d := by omega
            rw [hdj1, pow_one, hjeq, ite_eq_left_iff.mpr (fun hc => absurd ⟨rfl, hd1⟩ hc)]
            have hch : Nat.choose d (d - 1) = d := by
              rw [← Nat.choose_symm (by omega : d - 1 ≤ d), show d - (d - 1) = 1 by omega,
                Nat.choose_one_right]
            rw [hch]
          · have hge2 : 2 ≤ d - j := by omega
            have hnot : ¬ (j = d - 1 ∧ 1 ≤ d) := by omega
            rw [hm2 (d - j) hge2, smul_zero, ite_eq_right_iff.mpr (fun hc => absurd hc hnot)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd1 : 1 ≤ d := by omega
      have hmem : d - 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (d - 1)]
      · simp [hd1]
      · intro j _ hne
        exact ite_eq_right_iff.mpr (fun hc => absurd hc.1 hne)
      · intro hnot; exact absurd hmem hnot
  unfold evalPolyMat
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, hcomm_add, ihp, ihq, add_smul]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, hcomm_smul, hpow, Polynomial.derivative_monomial, Polynomial.eval_monomial,
      smul_smul]
    congr 1
    ring

/-- Proof of Section 5.2 (`r_max = 1` volume-density `C = -1` lock, canonical Jordan-block
bivector commutator, Ricci centralizer quotient eigenvalue, Möbius flow divergence, clopen
trace algebra, and Gallot--Tanno algebraic identity). -/
theorem section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno :
    section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Scalar eigenvalue lock
    intro C ρ t hρ0 hρ1 ht
    rcases ht with rfl | rfl
    · have hne : (0 : ℝ) - ρ ≠ 0 := by linarith
      field_simp [hne]; ring
    · have hne : (1 : ℝ) - ρ ≠ 0 := by linarith
      field_simp [hne]; ring
  · -- 2. Volume-density integration ⇒ C = -1
    intro m C Vol hm hVol heq
    have hmne : (m : ℝ) ≠ 0 := by positivity
    have hVne : Vol ≠ 0 := ne_of_gt hVol
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have h1 := (mul_eq_zero.mp heq).resolve_right hVne
    have h2 := (mul_eq_zero.mp h1).resolve_right hmne
    have h3 := (mul_eq_zero.mp h2).resolve_left hhalf
    linarith
  · -- 3. Canonical Jordan-block commutator [X, N] = -2ε N^{k-1}, [X, N^m] = 0 (m ≥ 2), Ricci quotient
    intro k hk ε hε
    dsimp only
    set X := wedgeBivector (ε • Matrix.of (h1Mat k)) (basisVec k 0) (basisVec k 1)
    set N := nilpOpReal k
    have hXN : matComm X N = (-2 * ε) • (N ^ (k - 1)) := by
      ext i j
      simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [nilpOpReal_pow_apply]
      have h1 :
          ∑ l : Fin k, X i l * N l j =
            if i.val = 0 ∧ j.val = k - 1 then -ε else 0 := by
        have hsum :
            ∑ l : Fin k, X i l * N l j =
              ∑ l : Fin k,
                (if (i.val = 1 ∧ l.val = k - 1 ∧ j.val = l.val + 1) then ε
                 else if (i.val = 0 ∧ l.val = k - 2 ∧ j.val = l.val + 1) then -ε
                 else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [X, N]
          rw [wedge_e0_e1_apply k hk ε i l]
          dsimp [nilpOpReal, nilpMat]
          split_ifs <;> simp_all
        rw [hsum]
        by_cases hij : i.val = 0 ∧ j.val = k - 1
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hij hc)]
          rw [Finset.sum_eq_single ⟨k - 2, by omega⟩]
          · have hb : i.val = 0 ∧ k - 2 = k - 2 ∧ j.val = k - 2 + 1 := by omega
            have ha : ¬ (i.val = 1 ∧ k - 2 = k - 1 ∧ j.val = k - 2 + 1) := by omega
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc ha),
              ite_eq_left_iff.mpr (fun hc => absurd hb hc)]
          · intro l _ hne
            have hl : l.val ≠ k - 2 := fun h => hne (Fin.ext h)
            have ha : ¬ (i.val = 1 ∧ l.val = k - 1 ∧ j.val = l.val + 1) := by omega
            have hb : ¬ (i.val = 0 ∧ l.val = k - 2 ∧ j.val = l.val + 1) := by omega
            simp [ha, hb]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hij)]
          refine Finset.sum_eq_zero fun l _ => ?_
          have ha : ¬ (i.val = 1 ∧ l.val = k - 1 ∧ j.val = l.val + 1) := by omega
          have hb : ¬ (i.val = 0 ∧ l.val = k - 2 ∧ j.val = l.val + 1) := by omega
          simp [ha, hb]
      have h2 :
          ∑ l : Fin k, N i l * X l j =
            if i.val = 0 ∧ j.val = k - 1 then ε else 0 := by
        have hsum :
            ∑ l : Fin k, N i l * X l j =
              ∑ l : Fin k,
                (if (l.val = i.val + 1 ∧ l.val = 1 ∧ j.val = k - 1) then ε
                 else if (l.val = i.val + 1 ∧ l.val = 0 ∧ j.val = k - 2) then -ε
                 else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [X, N]
          rw [wedge_e0_e1_apply k hk ε l j]
          dsimp [nilpOpReal, nilpMat]
          split_ifs <;> first | (simp_all; done) | (exfalso; have := i.isLt; have := j.isLt; have := l.isLt; omega)
        rw [hsum]
        by_cases hij : i.val = 0 ∧ j.val = k - 1
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hij hc)]
          rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · have ha : (1 : ℕ) = i.val + 1 ∧ (1 : ℕ) = 1 ∧ j.val = k - 1 := by omega
            exact ite_eq_left_iff.mpr (fun hc => absurd ha hc)
          · intro l _ hne
            have hl : l.val ≠ 1 := fun h => hne (Fin.ext h)
            have ha : ¬ (l.val = i.val + 1 ∧ l.val = 1 ∧ j.val = k - 1) := by omega
            have hb : ¬ (l.val = i.val + 1 ∧ l.val = 0 ∧ j.val = k - 2) := by omega
            simp [ha, hb]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hij)]
          refine Finset.sum_eq_zero fun l _ => ?_
          have ha : ¬ (l.val = i.val + 1 ∧ l.val = 1 ∧ j.val = k - 1) := by omega
          have hb : ¬ (l.val = i.val + 1 ∧ l.val = 0 ∧ j.val = k - 2) := by omega
          simp [ha, hb]
      rw [h1, h2]
      by_cases hij : i.val = 0 ∧ j.val = k - 1
      · have hRHS : j.val = i.val + (k - 1) := by omega
        simp [hij]
        ring
      · have hRHS : ¬ j.val = i.val + (k - 1) := by omega
        simp [hij, hRHS]
    have hXN_ne : matComm X N ≠ 0 := by
      rw [hXN]
      intro h0
      have hent := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨k - 1, by omega⟩
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent
      rw [nilpOpReal_pow_apply] at hent
      simp only [zero_add, ↓reduceIte, mul_one] at hent
      rcases hε with rfl | rfl <;> norm_num at hent
    have hXNm : ∀ m : ℕ, 2 ≤ m → matComm X (N ^ m) = 0 := by
      intro m hm
      ext i j
      simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
      have h1 : ∑ l : Fin k, X i l * (N ^ m) l j = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        dsimp only [X, N]
        rw [wedge_e0_e1_apply k hk ε i l, nilpOpReal_pow_apply]
        split_ifs <;> first | (ring; done) | (exfalso; have := i.isLt; have := j.isLt; have := l.isLt; omega)
      have h2 : ∑ l : Fin k, (N ^ m) i l * X l j = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        dsimp only [X, N]
        rw [wedge_e0_e1_apply k hk ε l j, nilpOpReal_pow_apply]
        split_ifs <;> first | (ring; done) | (exfalso; have := i.isLt; have := j.isLt; have := l.isLt; omega)
      rw [h1, h2, sub_zero]
    refine ⟨hXN, hXN_ne, hXNm, ?_⟩
    intro c0 P RX hricci
    have hPcomm := matComm_poly_shift X N hXNm c0 P
    have hcomm_sub :
        matComm (RX - P.derivative.eval c0 • X) (c0 • (1 : Matrix (Fin k) (Fin k) ℝ) + N) =
          matComm RX (c0 • 1 + N) - P.derivative.eval c0 • matComm X (c0 • 1 + N) := by
      unfold matComm
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      abel
    have hcomm_XN_shift :
        matComm X (c0 • (1 : Matrix (Fin k) (Fin k) ℝ) + N) = matComm X N := by
      unfold matComm
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    rw [hcomm_sub, hricci, hPcomm, hcomm_XN_shift, sub_self]
  · -- 4. Möbius flow ODE and unboundedness of f'(0), f'(1)
    intro x hx0 hx1
    have hden_pos : ∀ t : ℝ, 0 < Real.exp (-t) + (1 - Real.exp (-t)) * x := by
      intro t
      have hrew : Real.exp (-t) + (1 - Real.exp (-t)) * x = Real.exp (-t) * (1 - x) + x := by ring
      rw [hrew]
      have : 0 < Real.exp (-t) * (1 - x) := mul_pos (Real.exp_pos _) (by linarith)
      linarith
    constructor
    · intro t
      have hdp := hden_pos t
      have hpos : 0 < mobiusFlow t x := div_pos hx0 hdp
      have hlt1 : mobiusFlow t x < 1 := by
        unfold mobiusFlow
        rw [div_lt_one hdp]
        have : 0 < Real.exp (-t) * (1 - x) := mul_pos (Real.exp_pos _) (by linarith)
        linarith
      refine ⟨hpos, hlt1, ?_⟩
      have hden_der : HasDerivAt (fun s : ℝ => Real.exp (-s) + (1 - Real.exp (-s)) * x)
          (-Real.exp (-t) * (1 - x)) t := by
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).mul_const x
        exact (hexp.fun_add h1).congr_deriv (by ring)
      have hinv := (hden_der.inv (ne_of_gt hdp)).const_mul x
      have hmob : HasDerivAt (fun s => mobiusFlow s x)
          (x * (-(-Real.exp (-t) * (1 - x)) / (Real.exp (-t) + (1 - Real.exp (-t)) * x) ^ 2)) t :=
        hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          dsimp only [mobiusFlow, Pi.inv_apply]
          exact div_eq_mul_inv _ _)
      refine hmob.congr_deriv ?_
      unfold mobiusFlow
      set D : ℝ := Real.exp (-t) + (1 - Real.exp (-t)) * x
      have hne : D ≠ 0 := ne_of_gt hdp
      have h1sub : 1 - x / D = (Real.exp (-t) * (1 - x)) / D := by
        rw [one_sub_div hne]; congr 1; dsimp [D]; ring
      rw [h1sub]
      field_simp [hne]
    · intro B hB M
      have hBpos : 0 < |B| := abs_pos.mpr hB
      have h1x : 0 < 1 - x := by linarith
      constructor
      · have hcoef : 0 < |B| * ((1 - x) / x) := mul_pos hBpos (div_pos h1x hx0)
        set t : ℝ := -Real.log (max 1 ((|M| + 1) / (|B| * ((1 - x) / x))))
        refine ⟨t, ?_⟩
        have hval : fDerivAt0 B (mobiusFlow t x) = -B * ((1 - x) / x) * Real.exp (-t) := by
          unfold fDerivAt0 mobiusFlow
          set D : ℝ := Real.exp (-t) + (1 - Real.exp (-t)) * x
          have hDne : D ≠ 0 := ne_of_gt (hden_pos t)
          have hxne : x ≠ 0 := ne_of_gt hx0
          have h1sub : 1 - x / D = (Real.exp (-t) * (1 - x)) / D := by
            rw [one_sub_div hDne]; congr 1; dsimp [D]; ring
          rw [h1sub]
          field_simp [hDne, hxne]
        rw [hval, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos h1x hx0),
          abs_of_pos (Real.exp_pos (-t))]
        have hexp_t : Real.exp (-t) = max 1 ((|M| + 1) / (|B| * ((1 - x) / x))) := by
          dsimp [t]; rw [neg_neg, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        rw [hexp_t]
        have hge : (|M| + 1) / (|B| * ((1 - x) / x)) ≤ max 1 ((|M| + 1) / (|B| * ((1 - x) / x))) :=
          le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hcoef)
        rw [mul_div_cancel₀ _ (ne_of_gt hcoef)] at hmul
        linarith [le_abs_self M]
      · have hcoef : 0 < |B| * (x / (1 - x)) := mul_pos hBpos (div_pos hx0 h1x)
        set t : ℝ := Real.log (max 1 ((|M| + 1) / (|B| * (x / (1 - x)))))
        refine ⟨t, ?_⟩
        have hval : fDerivAt1 B (mobiusFlow t x) = -B * (x / (1 - x)) * Real.exp t := by
          unfold fDerivAt1 mobiusFlow
          set D : ℝ := Real.exp (-t) + (1 - Real.exp (-t)) * x
          have hDne : D ≠ 0 := ne_of_gt (hden_pos t)
          have h1xne : 1 - x ≠ 0 := ne_of_gt h1x
          have hexp_ne : Real.exp (-t) ≠ 0 := ne_of_gt (Real.exp_pos (-t))
          have h1sub : 1 - x / D = (Real.exp (-t) * (1 - x)) / D := by
            rw [one_sub_div hDne]; congr 1; dsimp [D]; ring
          rw [h1sub, Real.exp_neg t]
          have hexp_pos_ne : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
          field_simp [hDne, h1xne, hexp_pos_ne]
        rw [hval, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hx0 h1x),
          abs_of_pos (Real.exp_pos t)]
        have hexp_t : Real.exp t = max 1 ((|M| + 1) / (|B| * (x / (1 - x)))) :=
          Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))
        rw [hexp_t]
        have hge : (|M| + 1) / (|B| * (x / (1 - x))) ≤ max 1 ((|M| + 1) / (|B| * (x / (1 - x)))) :=
          le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hcoef)
        rw [mul_div_cancel₀ _ (ne_of_gt hcoef)] at hmul
        linarith [le_abs_self M]
  · -- 5. Clopen trace denominators
    intro n B ρ hn
    constructor
    · push_cast; ring
    · rw [Nat.cast_sub hn]; push_cast; ring
  · -- 6. Gallot-Tanno 3rd-order algebraic identity
    intro V g dμ lamFlat B0 hsym hdμ X Y Z
    rw [hdμ X, hsym X Y]
    ring

end ProjectiveLO.Proofs

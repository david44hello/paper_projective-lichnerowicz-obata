-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Section 5.1 (`r_max ≥ 2` Elimination: ODE Integration, Constant Equality, Divided-Difference Bounds, and `r_max = 2` Curvature Blowup)
-/

public section

namespace ProjectiveLO.Proofs

open ProjectiveLO.CoreEngines
open ProjectiveLO.Paper

private lemma contDiffAt_deriv_of_le {n m : ℕ} {F : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ n F t) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv F) t := by
  have hev : ∀ᶠ s in nhds t, ContDiffAt ℝ n F s :=
    hF.eventually (by simp)
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp hev
  have hU : ContDiffOn ℝ n F U := fun s hs => ContDiffAt.contDiffWithinAt (hUsub hs)
  have hUd : ContDiffOn ℝ m (deriv F) U := hU.deriv_of_isOpen hUopen (by exact_mod_cast hmn)
  exact hUd.contDiffAt (hUopen.mem_nhds htU)

private lemma poly_contDiff (n : ℕ) (Q : Polynomial ℝ) :
    ContDiff ℝ n (fun t : ℝ => Q.eval t) := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have : (fun t : ℝ => (p + q).eval t) = fun t => p.eval t + q.eval t := by
      ext t; exact Polynomial.eval_add
    rw [this]; exact ihp.add ihq
  | monomial d a =>
    have : (fun t : ℝ => (Polynomial.monomial d a).eval t) = fun t => a * t ^ d := by
      ext t; exact Polynomial.eval_monomial
    rw [this]; exact contDiff_const.mul (contDiff_id.pow d)

private lemma iteratedDeriv_poly_eval :
    ∀ (m : ℕ) (Q : Polynomial ℝ) (t : ℝ),
      iteratedDeriv m (fun s : ℝ => Q.eval s) t = (Polynomial.derivative^[m] Q).eval t := by
  intro m
  induction m with
  | zero => intro Q t; simp [iteratedDeriv_zero]
  | succ m ihm =>
    intro Q t
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun s : ℝ => Q.eval s) = fun s => Q.derivative.eval s := by
      ext s; exact (Polynomial.hasDerivAt Q s).deriv
    rw [hd, ihm]

private lemma iterate_derivative_X_pow_eq :
    ∀ n : ℕ, Polynomial.derivative^[n] (Polynomial.X ^ n : Polynomial ℝ) =
      Polynomial.C (Nat.factorial n : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow]
    have hlin : ∀ (m : ℕ) (c : ℝ) (P : Polynomial ℝ),
        Polynomial.derivative^[m] (Polynomial.C c * P) =
          Polynomial.C c * Polynomial.derivative^[m] P := by
      intro m c P
      induction m generalizing P with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Polynomial.derivative_C_mul, ihm]
    rw [Nat.add_sub_cancel, hlin, ih, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

private lemma iterate_derivative_monic (Q : Polynomial ℝ) (hM : Q.Monic) :
    Polynomial.derivative^[Q.natDegree] Q = Polynomial.C (Nat.factorial Q.natDegree : ℝ) := by
  set d : ℕ := Q.natDegree
  set R : Polynomial ℝ := Q - Polynomial.X ^ d
  have hQeq : Q = Polynomial.X ^ d + R := by dsimp [R]; ring
  have hRdeg : R.natDegree < d ∨ R = 0 := by
    by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      have hle : R.natDegree ≤ d := by
        refine (Polynomial.natDegree_sub_le Q (Polynomial.X ^ d)).trans ?_
        simp [d]
      have hne : R.natDegree ≠ d := by
        intro heq
        have hc : R.coeff d = 0 := by
          dsimp [R]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self]
          have : Q.coeff d = 1 := hM.coeff_natDegree
          linarith
        have hlc : R.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq]; exact hc
        exact hR0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
      omega
  have hlin_add : ∀ (m : ℕ) (P₁ P₂ : Polynomial ℝ),
      Polynomial.derivative^[m] (P₁ + P₂) =
        Polynomial.derivative^[m] P₁ + Polynomial.derivative^[m] P₂ := by
    intro m
    induction m with
    | zero => intro P₁ P₂; rfl
    | succ m ihm =>
      intro P₁ P₂
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        Polynomial.derivative_add, ihm]
  have hR0 : Polynomial.derivative^[d] R = 0 := by
    rcases hRdeg with hlt | hRz
    · exact Polynomial.iterate_derivative_eq_zero hlt
    · rw [hRz]
      have hzero : ∀ m : ℕ, Polynomial.derivative^[m] (0 : Polynomial ℝ) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihk]
      exact hzero d
  rw [hQeq, hlin_add, iterate_derivative_X_pow_eq d, hR0, add_zero]

private lemma lc_ode_integration (r : ℕ) (C : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t ≠ 0 ∧
      HasDerivAt F (F t * (((1 + (r : ℝ) + C) / t) + C / (1 - t))) t) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t = lcProfile a C r t := by
  set α : ℝ := 1 + (r : ℝ) + C
  set g : ℝ → ℝ := fun t => F t * (1 - t) ^ C * t ^ (-α)
  have hgderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ C) (C * (1 - t) ^ (C - 1) * (-1)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht1))).comp t hsub
    have h2 : HasDerivAt (fun s : ℝ => s ^ (-α)) ((-α) * t ^ (-α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0))
    have h12 := ((hF t ht).2.fun_mul h1).fun_mul h2
    have hrpow1 : (1 - t) ^ (C - 1) = (1 - t) ^ C / (1 - t) := by
      rw [Real.rpow_sub ht1, Real.rpow_one]
    have hrpow2 : t ^ (-α - 1) = t ^ (-α) / t := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
    have hval :
        (F t * (α / t + C / (1 - t)) * (1 - t) ^ C +
            F t * (C * (1 - t) ^ (C - 1) * -1)) * t ^ (-α) +
          F t * (1 - t) ^ C * (-α * t ^ (-α - 1)) = 0 := by
      rw [hrpow1, hrpow2]
      have htne : t ≠ 0 := ne_of_gt ht0
      have h1ne : 1 - t ≠ 0 := ne_of_gt ht1
      field_simp [htne, h1ne]
      ring
    exact h12.congr_deriv hval
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set a : ℝ := g (1 / 2)
  have ha_ne : a ≠ 0 := by
    dsimp [a, g]
    have hFhalf : F (1 / 2) ≠ 0 := (hF (1 / 2) hhalf).1
    have h1 : ((1 : ℝ) - 1 / 2) ^ C ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) C)
    have h2 : ((1 / 2 : ℝ)) ^ (-α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) (-α))
    exact mul_ne_zero (mul_ne_zero hFhalf h1) h2
  refine ⟨a, ha_ne, fun t ht => ?_⟩
  have hgt : g t = a := by
    by_cases heq : t = 1 / 2
    · rw [heq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt'
      · have hsub : Set.Icc t (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
          ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hhalf.2⟩
        have hcont : ContinuousOn g (Set.Icc t (1 / 2)) := fun s hs =>
          (hgderiv s (hsub hs)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo t (1 / 2)) := fun s hs =>
          (hgderiv s (hsub (Set.Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hlt hcont hdiff
        rw [(hgderiv c (hsub (Set.Ioo_subset_Icc_self hc))).deriv] at hmv
        have hne : (1 / 2 : ℝ) - t ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp hmv.symm).resolve_right hne
        linarith
      · have hsub : Set.Icc (1 / 2) t ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
          ⟨lt_of_lt_of_le hhalf.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have hcont : ContinuousOn g (Set.Icc (1 / 2) t) := fun s hs =>
          (hgderiv s (hsub hs)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo (1 / 2) t) := fun s hs =>
          (hgderiv s (hsub (Set.Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hgt' hcont hdiff
        rw [(hgderiv c (hsub (Set.Ioo_subset_Icc_self hc))).deriv] at hmv
        have hne : t - 1 / 2 ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp hmv.symm).resolve_right hne
        linarith
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hinv1 : (1 - t) ^ C * (1 - t) ^ (-C) = 1 := by
    rw [← Real.rpow_add ht1, add_neg_cancel, Real.rpow_zero]
  have hinv2 : t ^ (-α) * t ^ α = 1 := by
    rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
  unfold lcProfile
  calc F t = F t * 1 * 1 := by ring
    _ = F t * ((1 - t) ^ C * (1 - t) ^ (-C)) * (t ^ (-α) * t ^ α) := by rw [hinv1, hinv2]
    _ = (F t * (1 - t) ^ C * t ^ (-α)) * (1 - t) ^ (-C) * t ^ α := by ring
    _ = a * (1 - t) ^ (-C) * t ^ α := by rw [← hgt]

private lemma piProd_ne_zero_of_strictMono {r : ℕ} {ρ : Fin r → ℝ} (hρ : StrictMono ρ)
    (i : Fin r) : piProd ρ i ≠ 0 := by
  unfold piProd
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (hρ.injective.ne hne.symm)

private lemma piProd_scale {r : ℕ} (ε : ℝ) (c : Fin r → ℝ) (i : Fin r) :
    piProd (fun j => ε * c j) i = ε ^ (r - 1) * piProd c i := by
  unfold piProd
  have h1 : ∏ j ∈ Finset.univ.erase i, (ε * c i - ε * c j) =
      ∏ j ∈ Finset.univ.erase i, (ε * (c i - c j)) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

private lemma piProd_one_sub_rev {r : ℕ} (ε : ℝ) (c : Fin r → ℝ) (i : Fin r) :
    piProd (fun j => 1 - ε * c (Fin.rev j)) i =
      (-1 : ℝ) ^ (r - 1) * piProd (fun j => ε * c j) (Fin.rev i) := by
  unfold piProd
  have h1 :
      ∏ j ∈ Finset.univ.erase i, ((1 - ε * c (Fin.rev i)) - (1 - ε * c (Fin.rev j))) =
        ∏ j ∈ Finset.univ.erase i, ((-1 : ℝ) * (ε * c (Fin.rev i) - ε * c (Fin.rev j))) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  congr 1
  refine Finset.prod_bij (fun j _ => Fin.rev j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun heq => hj (Fin.rev_injective heq)
  · intro j₁ _ j₂ _ heq
    exact Fin.rev_injective heq
  · intro j hj
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun heq => hj (by rw [← Fin.rev_rev j, heq])
  · intro j _; rfl

private lemma constants_equal_of_bdd (r : ℕ) (C : ℝ) (a : Fin r → ℝ)
    (hbdd : ∃ B : ℝ, ∀ ρ ∈ OpenSimplex r,
      |divDiffSum (fun i => lcProfile (a i) C r) ρ| ≤ B) :
    ∀ i j : Fin r, a i = a j := by
  rcases hbdd with ⟨B, hB⟩
  have hadj : ∀ (i : Fin r) (hi : i.val + 1 < r), a i = a ⟨i.val + 1, hi⟩ := by
    intro i hi
    set i1 : Fin r := ⟨i.val + 1, hi⟩
    have hi_ne : i ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
    set p : Fin r → ℝ := fun j =>
      if j.val < i.val then ((j.val + 1 : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ))
      else if j = i ∨ j = i1 then 1 / 2
      else 1 / 2 + ((j.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ))
    set ρ : ℝ → Fin r → ℝ := fun δ j =>
      if j = i then 1 / 2 - δ else if j = i1 then 1 / 2 + δ else p j
    have hden_pos : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) := by positivity
    set δmax : ℝ := 1 / (4 * ((r + 1 : ℕ) : ℝ))
    have hδmax_pos : 0 < δmax := by dsimp [δmax]; positivity
    have hδmax_le : δmax ≤ 1 / 4 := by
      dsimp [δmax]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      linarith
    have hstep : 1 / (2 * ((r + 1 : ℕ) : ℝ)) = 2 * δmax := by
      dsimp [δmax]; field_simp; ring
    have hp_lt : ∀ j : Fin r, j.val < i.val →
        p j = ((j.val + 1 : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := fun j hj => by
      dsimp [p]; exact ite_eq_left_iff.mpr (fun h => absurd hj h)
    have hp_gt : ∀ j : Fin r, i.val + 1 < j.val →
        p j = 1 / 2 + ((j.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := fun j hj => by
      have hj1 : ¬ j.val < i.val := by omega
      have hj2 : ¬ (j = i ∨ j = i1) := by
        rintro (rfl | rfl)
        · omega
        · have : i1.val = i.val + 1 := rfl; omega
      dsimp [p]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hj1),
        ite_eq_right_iff.mpr (fun h => absurd h hj2)]
    have hρ_mem : ∀ δ : ℝ, 0 < δ → δ < δmax → ρ δ ∈ OpenSimplex r := by
      intro δ hδ0 hδ1
      have hle_lt : ∀ j : Fin r, j.val < i.val → p j < 1 / 2 - δ := by
        intro j hj
        rw [hp_lt j hj]
        have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ r)
        have h1 : ((j.val + 1 : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) ≤
            (r : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hle (le_of_lt hden_pos)
        have h2 : (r : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) + 2 * δmax = 1 / 2 := by
          dsimp [δmax]; push_cast; field_simp; ring
        linarith
      have hgt_lt : ∀ j : Fin r, i.val + 1 < j.val → 1 / 2 + δ < p j := by
        intro j hj
        rw [hp_gt j hj]
        have hge1 : (1 : ℝ) ≤ ((j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.val)
        have h1 : 2 * δmax ≤ ((j.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := by
          rw [← hstep]; exact div_le_div_of_nonneg_right hge1 (le_of_lt hden_pos)
        linarith
      constructor
      · intro j
        by_cases hji : j = i
        · rw [show ρ δ j = 1 / 2 - δ by dsimp [ρ]; simp [hji]]
          constructor <;> linarith
        · by_cases hji1 : j = i1
          · rw [show ρ δ j = 1 / 2 + δ by dsimp [ρ]; simp [hji1, hi_ne.symm]]
            constructor <;> linarith
          · rw [show ρ δ j = p j by dsimp [ρ]; simp [hji, hji1]]
            by_cases hjlt : j.val < i.val
            · rw [hp_lt j hjlt]
              constructor
              · positivity
              · exact (div_lt_one hden_pos).mpr (by exact_mod_cast (by omega : j.val + 1 < 2 * (r + 1)))
            · have hjgt : i.val + 1 < j.val := by
                have h1 : j.val ≠ i.val := fun h => hji (Fin.ext h)
                have h2 : j.val ≠ i.val + 1 := fun h => hji1 (Fin.ext h)
                omega
              rw [hp_gt j hjgt]
              constructor
              · positivity
              · have hdiv : ((j.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) < 1 / 2 := by
                  rw [div_lt_div_iff₀ hden_pos (by norm_num)]
                  have : ((j.val : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.val < r + 1)
                  linarith
                linarith
      · intro j₁ j₂ hlt
        have hlt_val : j₁.val < j₂.val := hlt
        -- Express ρ δ j by Trichotomy on j.val vs i.val and i.val + 1
        have hval_ρ : ∀ j : Fin r,
            (j.val < i.val → ρ δ j = p j) ∧
            (j.val = i.val → ρ δ j = 1 / 2 - δ) ∧
            (j.val = i.val + 1 → ρ δ j = 1 / 2 + δ) ∧
            (i.val + 1 < j.val → ρ δ j = p j) := by
          intro j
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have h1 : j ≠ i := fun heq => by subst heq; omega
            have h2 : j ≠ i1 := fun heq => by subst heq; have : i1.val = i.val + 1 := rfl; omega
            dsimp [ρ]; simp [h1, h2]
          · have h1 : j = i := Fin.ext h
            dsimp [ρ]; simp [h1]
          · have h1 : j ≠ i := fun heq => by subst heq; omega
            have h2 : j = i1 := Fin.ext h
            dsimp [ρ]; simp [h2, hi_ne.symm]
          · have h1 : j ≠ i := fun heq => by subst heq; omega
            have h2 : j ≠ i1 := fun heq => by subst heq; have : i1.val = i.val + 1 := rfl; omega
            dsimp [ρ]; simp [h1, h2]
        by_cases h1a : j₁.val < i.val
        · rw [(hval_ρ j₁).1 h1a]
          by_cases h2a : j₂.val < i.val
          · rw [(hval_ρ j₂).1 h2a, hp_lt j₁ h1a, hp_lt j₂ h2a]
            exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hlt_val 1) hden_pos
          · by_cases h2b : j₂.val = i.val
            · rw [(hval_ρ j₂).2.1 h2b]; exact hle_lt j₁ h1a
            · by_cases h2c : j₂.val = i.val + 1
              · rw [(hval_ρ j₂).2.2.1 h2c]; linarith [hle_lt j₁ h1a]
              · have h2d : i.val + 1 < j₂.val := by omega
                rw [(hval_ρ j₂).2.2.2 h2d]; linarith [hle_lt j₁ h1a, hgt_lt j₂ h2d]
        · by_cases h1b : j₁.val = i.val
          · rw [(hval_ρ j₁).2.1 h1b]
            by_cases h2c : j₂.val = i.val + 1
            · rw [(hval_ρ j₂).2.2.1 h2c]; linarith
            · have h2d : i.val + 1 < j₂.val := by omega
              rw [(hval_ρ j₂).2.2.2 h2d]; linarith [hgt_lt j₂ h2d]
          · by_cases h1c : j₁.val = i.val + 1
            · have h2d : i.val + 1 < j₂.val := by omega
              rw [(hval_ρ j₁).2.2.1 h1c, (hval_ρ j₂).2.2.2 h2d]
              exact hgt_lt j₂ h2d
            · have h1d : i.val + 1 < j₁.val := by omega
              have h2d : i.val + 1 < j₂.val := by omega
              rw [(hval_ρ j₁).2.2.2 h1d, (hval_ρ j₂).2.2.2 h2d, hp_gt j₁ h1d, hp_gt j₂ h2d]
              linarith [div_lt_div_of_pos_right (by exact_mod_cast hlt_val : ((j₁.val : ℕ) : ℝ) < ((j₂.val : ℕ) : ℝ)) hden_pos]
    have hlim0 : Filter.Tendsto
        (fun δ : ℝ => (2 * δ) * divDiffSum (fun j => lcProfile (a j) C r) (ρ δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have h0 : Filter.Tendsto (fun δ : ℝ => 2 * δ * |B|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * 0 * |B|)) :=
          (((continuous_const.mul continuous_id).mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h0)
      have hIoo : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧ δ < δmax :=
        Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds hδmax_pos))
      filter_upwards [hIoo] with δ ⟨hδ0, hδ1⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * δ)]
      exact mul_le_mul_of_nonneg_left (le_trans (hB (ρ δ) (hρ_mem δ hδ0 hδ1)) (le_abs_self B)) (by linarith)
    set rest : Finset (Fin r) := (Finset.univ.erase i).erase i1
    set Q0 : ℝ := ∏ k ∈ rest, (1 / 2 - p k)
    have hp_ne_half : ∀ k ∈ rest, p k ≠ 1 / 2 := by
      intro k hk
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      by_cases hlt : k.val < i.val
      · rw [hp_lt k hlt]
        have hlt2 : ((k.val + 1 : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) < 1 / 2 := by
          rw [div_lt_div_iff₀ hden_pos (by norm_num)]
          have : ((k.val + 1 : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k.val + 1 < r + 1)
          linarith
        linarith
      · have hgt : i.val + 1 < k.val := by
          have h1 : k.val ≠ i.val := fun h => hk2 (Fin.ext h)
          have h2 : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
          omega
        rw [hp_gt k hgt]
        have hpos : 0 < ((k.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := by
          have : 0 < k.val := by omega
          positivity
        linarith
    have hQ0_ne : Q0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hp_ne_half k hk).symm
    have hp_inj : ∀ j ∈ rest, ∀ k : Fin r, k ≠ j → p j ≠ p k := by
      intro j hj k hkj
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      by_cases hk : k = i ∨ k = i1
      · have hpk : p k = 1 / 2 := by
          have hkl : ¬ k.val < i.val := by
            rcases hk with rfl | rfl
            · omega
            · have : i1.val = i.val + 1 := rfl; omega
          dsimp [p]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hkl), ite_eq_left_iff.mpr (fun h => absurd hk h)]
        rw [hpk]; exact hp_ne_half j hj
      · have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
        have hki : k ≠ i := fun h => hk (Or.inl h)
        have hki1 : k ≠ i1 := fun h => hk (Or.inr h)
        by_cases hjlt : j.val < i.val
        · rw [hp_lt j hjlt]
          by_cases hklt : k.val < i.val
          · rw [hp_lt k hklt]
            intro heq
            have := (div_left_inj' (ne_of_gt hden_pos)).mp heq
            have : j.val + 1 = k.val + 1 := by exact_mod_cast this
            omega
          · have hkgt : i.val + 1 < k.val := by
              have h1 : k.val ≠ i.val := fun h => hki (Fin.ext h)
              have h2 : k.val ≠ i.val + 1 := fun h => hki1 (Fin.ext h)
              omega
            rw [hp_gt k hkgt]
            have hlt1 : ((j.val + 1 : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) < 1 / 2 := by
              rw [div_lt_div_iff₀ hden_pos (by norm_num)]
              have : ((j.val + 1 : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.val + 1 < r + 1)
              linarith
            have hpos2 : 0 ≤ ((k.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := by positivity
            linarith
        · have hjgt : i.val + 1 < j.val := by
            have h1 : j.val ≠ i.val := fun h => hj2 (Fin.ext h)
            have h2 : j.val ≠ i.val + 1 := fun h => hj1 (Fin.ext h)
            omega
          rw [hp_gt j hjgt]
          by_cases hklt : k.val < i.val
          · rw [hp_lt k hklt]
            have hlt2 : ((k.val + 1 : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) < 1 / 2 := by
              rw [div_lt_div_iff₀ hden_pos (by norm_num)]
              have : ((k.val + 1 : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k.val + 1 < r + 1)
              linarith
            have hpos1 : 0 ≤ ((j.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := by positivity
            linarith
          · have hkgt : i.val + 1 < k.val := by
              have h1 : k.val ≠ i.val := fun h => hki (Fin.ext h)
              have h2 : k.val ≠ i.val + 1 := fun h => hki1 (Fin.ext h)
              omega
            rw [hp_gt k hkgt]
            intro heq
            have hsub : ((j.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) =
                ((k.val : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) := by linarith
            have := (div_left_inj' (ne_of_gt hden_pos)).mp hsub
            have : j.val = k.val := by exact_mod_cast this
            omega
    have hlc_cont : ∀ c0 : ℝ, ContinuousAt (lcProfile c0 C r) (1 / 2) := by
      intro c0
      unfold lcProfile
      have h1 : ContinuousAt (fun t : ℝ => (1 - t) ^ (-C)) (1 / 2) :=
        (Real.continuousAt_rpow_const (1 - 1 / 2 : ℝ) (-C) (Or.inl (by norm_num))).comp
          (continuous_const.sub continuous_id).continuousAt
      have h2 : ContinuousAt (fun t : ℝ => t ^ (1 + (r : ℝ) + C)) (1 / 2) :=
        Real.continuousAt_rpow_const (1 / 2 : ℝ) _ (Or.inl (by norm_num))
      exact (continuousAt_const.mul h1).mul h2
    have hterm_lim : ∀ j : Fin r,
        Filter.Tendsto
          (fun δ : ℝ => (2 * δ) * (lcProfile (a j) C r (ρ δ j) / piProd (ρ δ) j))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (if j = i then -(lcProfile (a i) C r (1 / 2) / Q0)
                 else if j = i1 then lcProfile (a i1) C r (1 / 2) / Q0
                 else 0)) := by
      intro j
      by_cases hji : j = i
      · rw [hji, ite_eq_left_iff.mpr (fun hc => absurd rfl hc)]
        have hev :
            (fun δ : ℝ => (2 * δ) * (lcProfile (a i) C r (ρ δ i) / piProd (ρ δ) i))
            =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            (fun δ : ℝ => -(lcProfile (a i) C r (1 / 2 - δ) /
              ∏ k ∈ rest, (1 / 2 - δ - p k))) := by
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hδne : δ ≠ 0 := ne_of_gt hδ
          have hpi : piProd (ρ δ) i = (-2 * δ) * ∏ k ∈ rest, (1 / 2 - δ - p k) := by
            unfold piProd
            have hmem : i1 ∈ (Finset.univ : Finset (Fin r)).erase i :=
              Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i1⟩
            rw [← Finset.mul_prod_erase _ _ hmem]
            have h1 : ρ δ i - ρ δ i1 = -2 * δ := by dsimp [ρ]; simp [hi_ne.symm]; ring
            rw [h1]
            congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
            have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            dsimp [ρ]; simp [hk1, hk2]
          have hρi : ρ δ i = 1 / 2 - δ := by dsimp [ρ]; simp
          rw [hpi, hρi]
          field_simp [hδne]
        refine Filter.Tendsto.congr' hev.symm ?_
        have hnum : Filter.Tendsto (fun δ : ℝ => lcProfile (a i) C r (1 / 2 - δ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (lcProfile (a i) C r (1 / 2))) := by
          have hsub : Filter.Tendsto (fun δ : ℝ => (1 / 2 : ℝ) - δ) (nhds 0) (nhds (1 / 2)) := by
            simpa using (by fun_prop : Continuous fun δ : ℝ => (1 / 2 : ℝ) - δ).tendsto 0
          exact ((hlc_cont (a i)).tendsto.comp hsub).mono_left nhdsWithin_le_nhds
        have hden : Filter.Tendsto (fun δ : ℝ => ∏ k ∈ rest, (1 / 2 - δ - p k))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds Q0) := by
          have h1 : Filter.Tendsto (fun δ : ℝ => ∏ k ∈ rest, (1 / 2 - δ - p k)) (nhds 0)
              (nhds (∏ k ∈ rest, (1 / 2 - 0 - p k))) :=
            (continuous_finsetProd rest fun k _ =>
              ((continuous_const.sub continuous_id).sub continuous_const)).tendsto 0
          simpa [Q0] using h1.mono_left nhdsWithin_le_nhds
        exact (hnum.div hden hQ0_ne).neg
      · by_cases hji1 : j = i1
        · rw [hji1, ite_eq_right_iff.mpr (fun hc => absurd hc hi_ne.symm),
            ite_eq_left_iff.mpr (fun hc => absurd rfl hc)]
          have hev :
              (fun δ : ℝ => (2 * δ) * (lcProfile (a i1) C r (ρ δ i1) / piProd (ρ δ) i1))
              =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
              (fun δ : ℝ => lcProfile (a i1) C r (1 / 2 + δ) /
                ∏ k ∈ rest, (1 / 2 + δ - p k)) := by
            filter_upwards [self_mem_nhdsWithin] with δ hδ
            have hδne : δ ≠ 0 := ne_of_gt hδ
            have hpi : piProd (ρ δ) i1 = (2 * δ) * ∏ k ∈ rest, (1 / 2 + δ - p k) := by
              unfold piProd
              have hmem : i ∈ (Finset.univ : Finset (Fin r)).erase i1 :=
                Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
              rw [← Finset.mul_prod_erase _ _ hmem]
              have h1 : ρ δ i1 - ρ δ i = 2 * δ := by dsimp [ρ]; simp [hi_ne.symm]; ring
              rw [h1]
              have herase : ((Finset.univ : Finset (Fin r)).erase i1).erase i = rest := by
                dsimp [rest]; exact Finset.erase_right_comm
              rw [herase]
              congr 1
              refine Finset.prod_congr rfl fun k hk => ?_
              have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
              have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              dsimp [ρ]; simp [hk1, hk2, hi_ne.symm]
            have hρi1 : ρ δ i1 = 1 / 2 + δ := by dsimp [ρ]; simp [hi_ne.symm]
            rw [hpi, hρi1]
            field_simp [hδne]
          refine Filter.Tendsto.congr' hev.symm ?_
          have hnum : Filter.Tendsto (fun δ : ℝ => lcProfile (a i1) C r (1 / 2 + δ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (lcProfile (a i1) C r (1 / 2))) := by
            have hadd : Filter.Tendsto (fun δ : ℝ => (1 / 2 : ℝ) + δ) (nhds 0) (nhds (1 / 2)) := by
              simpa using (by fun_prop : Continuous fun δ : ℝ => (1 / 2 : ℝ) + δ).tendsto 0
            exact ((hlc_cont (a i1)).tendsto.comp hadd).mono_left nhdsWithin_le_nhds
          have hden : Filter.Tendsto (fun δ : ℝ => ∏ k ∈ rest, (1 / 2 + δ - p k))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds Q0) := by
            have h1 : Filter.Tendsto (fun δ : ℝ => ∏ k ∈ rest, (1 / 2 + δ - p k)) (nhds 0)
                (nhds (∏ k ∈ rest, (1 / 2 + 0 - p k))) :=
              (continuous_finsetProd rest fun k _ =>
                ((continuous_const.add continuous_id).sub continuous_const)).tendsto 0
            simpa [Q0] using h1.mono_left nhdsWithin_le_nhds
          exact hnum.div hden hQ0_ne
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hji),
            ite_eq_right_iff.mpr (fun hc => absurd hc hji1)]
          have hj_rest : j ∈ rest :=
            Finset.mem_erase.mpr ⟨hji1, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
          have hρj : ∀ δ, ρ δ j = p j := fun δ => by dsimp [ρ]; simp [hji, hji1]
          have hpi_cont : Filter.Tendsto (fun δ : ℝ => piProd (ρ δ) j) (nhds 0) (nhds (piProd p j)) := by
            unfold piProd
            have hρ_tend : ∀ k : Fin r, Filter.Tendsto (fun δ : ℝ => ρ δ k) (nhds 0) (nhds (p k)) := by
              intro k
              by_cases hki : k = i
              · rw [hki]
                have hpi_eq : p i = 1 / 2 := by dsimp [p]; simp
                have hfun : (fun δ : ℝ => ρ δ i) = fun δ => (1 / 2 : ℝ) - δ := by
                  ext δ; dsimp [ρ]; simp
                rw [hpi_eq, hfun]
                simpa using (by fun_prop : Continuous fun δ : ℝ => (1 / 2 : ℝ) - δ).tendsto 0
              · by_cases hki1 : k = i1
                · rw [hki1]
                  have hpi1_eq : p i1 = 1 / 2 := by
                    have : ¬ i1.val < i.val := by have : i1.val = i.val + 1 := rfl; omega
                    dsimp [p]; simp [this]
                  have hfun : (fun δ : ℝ => ρ δ i1) = fun δ => (1 / 2 : ℝ) + δ := by
                    ext δ; dsimp [ρ]; simp [hi_ne.symm]
                  rw [hpi1_eq, hfun]
                  simpa using (by fun_prop : Continuous fun δ : ℝ => (1 / 2 : ℝ) + δ).tendsto 0
                · have hconst : (fun δ : ℝ => ρ δ k) = fun _ => p k := by
                    ext δ; dsimp [ρ]; simp [hki, hki1]
                  rw [hconst]; exact tendsto_const_nhds
            exact tendsto_finsetProd (Finset.univ.erase j) fun k _ =>
              (hρ_tend j).sub (hρ_tend k)
          have hpi_ne : piProd p j ≠ 0 := by
            unfold piProd
            exact Finset.prod_ne_zero_iff.mpr fun k hk =>
              sub_ne_zero.mpr (hp_inj j hj_rest k (Finset.mem_erase.mp hk).1)
          have h2δ : Filter.Tendsto (fun δ : ℝ => (2 : ℝ) * δ) (nhds 0) (nhds 0) := by
            simpa using (by fun_prop : Continuous fun δ : ℝ => (2 : ℝ) * δ).tendsto 0
          have hquot : Filter.Tendsto (fun δ : ℝ => lcProfile (a j) C r (p j) / piProd (ρ δ) j)
              (nhds 0) (nhds (lcProfile (a j) C r (p j) / piProd p j)) :=
            (tendsto_const_nhds (x := lcProfile (a j) C r (p j))).div hpi_cont hpi_ne
          have hprod : Filter.Tendsto (fun δ : ℝ => 2 * δ * (lcProfile (a j) C r (p j) / piProd (ρ δ) j)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (lcProfile (a j) C r (p j) / piProd p j))) := (h2δ.mul hquot).mono_left nhdsWithin_le_nhds
          have hfun_eq : (fun δ : ℝ => (2 * δ) * (lcProfile (a j) C r (ρ δ j) / piProd (ρ δ) j)) =
              (fun δ : ℝ => (2 * δ) * (lcProfile (a j) C r (p j) / piProd (ρ δ) j)) := by
            ext δ; rw [hρj δ]
          rw [hfun_eq]
          simpa using hprod
    have hsum_lim := tendsto_finsetSum Finset.univ fun j _ => hterm_lim j
    have hsum_eq :
        (fun δ : ℝ => ∑ j : Fin r, (2 * δ) * (lcProfile (a j) C r (ρ δ j) / piProd (ρ δ) j)) =
        (fun δ : ℝ => (2 * δ) * divDiffSum (fun j => lcProfile (a j) C r) (ρ δ)) := by
      ext δ; unfold divDiffSum; rw [Finset.mul_sum]
    rw [hsum_eq] at hsum_lim
    have hval_sum :
        ∑ j : Fin r, (if j = i then -(lcProfile (a i) C r (1 / 2) / Q0)
                      else if j = i1 then lcProfile (a i1) C r (1 / 2) / Q0
                      else 0) =
        -(lcProfile (a i) C r (1 / 2) / Q0) + lcProfile (a i1) C r (1 / 2) / Q0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i1⟩)]
      simp only [hi_ne.symm, ↓reduceIte]
      have hrest0 : ∑ j ∈ rest, (if j = i then -(lcProfile (a i) C r (1 / 2) / Q0)
          else if j = i1 then lcProfile (a i1) C r (1 / 2) / Q0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hj1, hj2]
      rw [show (Finset.univ.erase i).erase i1 = rest from rfl, hrest0, add_zero]
    rw [hval_sum] at hsum_lim
    have heq0 : -(lcProfile (a i) C r (1 / 2) / Q0) + lcProfile (a i1) C r (1 / 2) / Q0 = 0 :=
      tendsto_nhds_unique hsum_lim hlim0
    have hlc_eq : lcProfile (a i) C r (1 / 2) = lcProfile (a i1) C r (1 / 2) := by
      have h1 : (lcProfile (a i1) C r (1 / 2) - lcProfile (a i) C r (1 / 2)) / Q0 = 0 := by
        rw [sub_div]; linarith
      have hsub0 := (div_eq_zero_iff.mp h1).resolve_right hQ0_ne
      linarith
    unfold lcProfile at hlc_eq
    have hfac_ne : ((1 : ℝ) - 1 / 2) ^ (-C) * ((1 / 2 : ℝ)) ^ (1 + (r : ℝ) + C) ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
        (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
    have hmul_eq : a i * (((1 : ℝ) - 1 / 2) ^ (-C) * ((1 / 2 : ℝ)) ^ (1 + (r : ℝ) + C)) =
        a i1 * (((1 : ℝ) - 1 / 2) ^ (-C) * ((1 / 2 : ℝ)) ^ (1 + (r : ℝ) + C)) := by
      rw [← mul_assoc, ← mul_assoc]; exact hlc_eq
    exact mul_right_cancel₀ hfac_ne hmul_eq
  have hchain : ∀ (d : ℕ) (i : Fin r) (h : i.val + d < r), a i = a ⟨i.val + d, h⟩ := by
    intro d
    induction d with
    | zero => intro i h; rfl
    | succ d ih =>
      intro i h
      have h1 : i.val + d < r := by omega
      have h2 := ih i h1
      have h3 := hadj ⟨i.val + d, h1⟩ (by dsimp; omega)
      exact h2.trans (by simpa [Nat.add_assoc] using h3)
  intro i j
  rcases le_total i.val j.val with hij | hji
  · have h := hchain (j.val - i.val) i (by omega)
    exact h.trans (congrArg a (Fin.ext (by dsimp; omega)))
  · have h := hchain (i.val - j.val) j (by omega)
    exact (h.trans (congrArg a (Fin.ext (by dsimp; omega)))).symm

private lemma uniformDivDiff_eq_iteratedDeriv :
    ∀ (n : ℕ) (F : ℝ → ℝ) (x : Fin (n + 1) → ℝ),
      StrictMono x → ContDiffOn ℝ n F (Set.Icc (x 0) (x (Fin.last n))) →
      ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last n)),
        uniformDivDiff F x = iteratedDeriv n F ξ / (Nat.factorial n : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro F x _ _
    refine ⟨x 0, ⟨le_rfl, le_rfl⟩, ?_⟩
    simp [uniformDivDiff, piProd, iteratedDeriv_zero]
  | succ n _ =>
    intro F x hx hF
    set xInit : Fin (n + 1) → ℝ := fun j => x j.castSucc
    have hxInit_mono : StrictMono xInit := fun i j hij => hx (Fin.castSucc_lt_castSucc_iff.mpr hij)
    set K : ℝ := uniformDivDiff F x
    set lagPoly : Fin (n + 1) → Polynomial ℝ := fun i =>
      Polynomial.C (piProd xInit i)⁻¹ *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (xInit j))
    set P : Polynomial ℝ := ∑ i : Fin (n + 1), Polynomial.C (F (xInit i)) * lagPoly i
    set ω : Polynomial ℝ := ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (xInit j))
    set Φ : ℝ → ℝ := fun t => F t - P.eval t - K * ω.eval t
    have hP_eval : ∀ i : Fin (n + 1), P.eval (xInit i) = F (xInit i) := by
      intro i
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [Finset.sum_eq_single i]
      · have hlag : (lagPoly i).eval (xInit i) = 1 := by
          simp only [lagPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X]
          exact inv_mul_cancel₀ (piProd_ne_zero_of_strictMono hxInit_mono i)
        rw [hlag, mul_one]
      · intro k _ hki
        have hlag0 : (lagPoly k).eval (xInit i) = 0 := by
          simp only [lagPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X]
          have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
          rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
        rw [hlag0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hω_eval : ∀ i : Fin (n + 1), ω.eval (xInit i) = 0 := by
      intro i
      simp only [ω, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hΦ_zero : ∀ i : Fin (n + 2), Φ (x i) = 0 := by
      intro i
      by_cases hi : i = Fin.last (n + 1)
      · subst hi
        have hω_last : ω.eval (x (Fin.last (n + 1))) = piProd x (Fin.last (n + 1)) := by
          simp only [ω, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, piProd]
          refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
          · intro j _
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact (Fin.castSucc_lt_last j).ne
          · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            have hlt : j.val < n + 1 := by
              have := j.isLt
              have hne : j.val ≠ n + 1 := fun h => hj (Fin.ext h)
              omega
            exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _; rfl
        have hP_last :
            P.eval (x (Fin.last (n + 1))) =
              -(ω.eval (x (Fin.last (n + 1))) *
                ∑ i : Fin (n + 1), F (x i.castSucc) / piProd x i.castSucc) := by
          simp only [P, lagPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcast :
              piProd x i.castSucc =
                (x i.castSucc - x (Fin.last (n + 1))) * piProd xInit i := by
            unfold piProd
            have hmem : Fin.last (n + 1) ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.castSucc := by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              exact (Fin.castSucc_lt_last i).ne'
            rw [← Finset.mul_prod_erase _ _ hmem]
            congr 1
            symm
            refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
              exact ⟨(Fin.castSucc_lt_last j).ne, fun h => hj (Fin.castSucc_injective _ h)⟩
            · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective _ h
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              have hlt : j.val < n + 1 := by
                have := j.isLt
                have hne : j.val ≠ n + 1 := fun h => hj.1 (Fin.ext h)
                omega
              refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              exact fun h => hj.2 (Fin.ext (by simpa [Fin.ext_iff] using h))
            · intro j _; rfl
          have hω_split :
              ω.eval (x (Fin.last (n + 1))) =
                (x (Fin.last (n + 1)) - xInit i) *
                  ∏ j ∈ Finset.univ.erase i, (x (Fin.last (n + 1)) - xInit j) := by
            simp only [ω, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hne_diff : x (Fin.last (n + 1)) - x i.castSucc ≠ 0 :=
            sub_ne_zero.mpr (hx (Fin.castSucc_lt_last i)).ne'
          have hne_diff' : x i.castSucc - x (Fin.last (n + 1)) ≠ 0 :=
            sub_ne_zero.mpr (hx (Fin.castSucc_lt_last i)).ne
          have hne_pi : piProd xInit i ≠ 0 := piProd_ne_zero_of_strictMono hxInit_mono i
          rw [hcast, hω_split]
          dsimp only [xInit] at hne_pi ⊢
          have hneg : x i.castSucc - x (Fin.last (n + 1)) = -(x (Fin.last (n + 1)) - x i.castSucc) := by ring
          rw [hneg]
          field_simp [hne_diff, hne_pi]
        have hK_split :
            K = F (x (Fin.last (n + 1))) / piProd x (Fin.last (n + 1)) +
              ∑ i : Fin (n + 1), F (x i.castSucc) / piProd x i.castSucc := by
          dsimp [K, uniformDivDiff]
          rw [Fin.sum_univ_castSucc]
          ring
        have hne_last : piProd x (Fin.last (n + 1)) ≠ 0 :=
          piProd_ne_zero_of_strictMono hx (Fin.last (n + 1))
        dsimp [Φ]
        rw [hP_last, hK_split, hω_last]
        field_simp [hne_last]
        ring
      · have hlt : i.val < n + 1 := by
          have := i.isLt
          have hne : i.val ≠ n + 1 := fun h => hi (Fin.ext h)
          omega
        have hx_eq : x i = xInit ⟨i.val, hlt⟩ := rfl
        dsimp [Φ]
        rw [hx_eq, hP_eval, hω_eval]
        ring
    have hΦ_smooth : ContDiffOn ℝ (n + 1) Φ (Set.Icc (x 0) (x (Fin.last (n + 1)))) := by
      have hP_sm : ContDiff ℝ (n + 1) (fun t => P.eval t) := poly_contDiff (n + 1) P
      have hω_sm : ContDiff ℝ (n + 1) (fun t => K * ω.eval t) :=
        contDiff_const.mul (poly_contDiff (n + 1) ω)
      exact (hF.sub hP_sm.contDiffOn).sub hω_sm.contDiffOn
    have hrolle : ∀ (m : ℕ) (g : ℝ → ℝ) (pts : Fin (m + 1) → ℝ),
        StrictMono pts → ContDiffOn ℝ m g (Set.Icc (pts 0) (pts (Fin.last m))) →
        (∀ i, g (pts i) = 0) →
        ∃ ξ ∈ Set.Icc (pts 0) (pts (Fin.last m)), iteratedDeriv m g ξ = 0 := by
      intro m
      induction m with
      | zero =>
        intro g pts _ _ hgz
        exact ⟨pts 0, ⟨le_rfl, le_rfl⟩, by simpa [iteratedDeriv_zero] using hgz 0⟩
      | succ m ihm =>
        intro g pts hpts hg hgz
        have hex : ∀ i : Fin (m + 1),
            ∃ c ∈ Set.Ioo (pts i.castSucc) (pts i.succ), deriv g c = 0 := by
          intro i
          have hlt : pts i.castSucc < pts i.succ := hpts (Fin.castSucc_lt_succ (i := i))
          have hsub : Set.Icc (pts i.castSucc) (pts i.succ) ⊆
              Set.Icc (pts 0) (pts (Fin.last (m + 1))) := fun s hs =>
            ⟨le_trans (hpts.monotone (Fin.zero_le _)) hs.1,
              le_trans hs.2 (hpts.monotone (Fin.le_last _))⟩
          have hcont : ContinuousOn g (Set.Icc (pts i.castSucc) (pts i.succ)) :=
            (hg.mono hsub).continuousOn
          obtain ⟨c, hc, hder⟩ := exists_deriv_eq_zero hlt hcont (by rw [hgz, hgz])
          exact ⟨c, hc, hder⟩
        choose pts' hpts'_mem hpts'_zero using hex
        have hpts'_mono : StrictMono pts' := by
          intro i j hij
          have h1 := (hpts'_mem i).2
          have h2 : pts i.succ ≤ pts j.castSucc :=
            hpts.monotone (show i.succ ≤ j.castSucc by exact Nat.succ_le_of_lt hij)
          have h3 := (hpts'_mem j).1
          linarith
        have hsub' : Set.Icc (pts' 0) (pts' (Fin.last m)) ⊆
            Set.Ioo (pts 0) (pts (Fin.last (m + 1))) := by
          intro s hs
          have h0 := (hpts'_mem 0).1
          have hL : pts' (Fin.last m) < pts (Fin.last (m + 1)) := by
            simpa [Fin.succ_last] using (hpts'_mem (Fin.last m)).2
          exact ⟨lt_of_lt_of_le h0 hs.1, lt_of_le_of_lt hs.2 hL⟩
        have hg_deriv_sm : ContDiffOn ℝ m (deriv g) (Set.Icc (pts' 0) (pts' (Fin.last m))) :=
          ((hg.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_cast)).mono hsub'
        obtain ⟨ξ, hξ_mem, hξ_zero⟩ := ihm (deriv g) pts' hpts'_mono hg_deriv_sm hpts'_zero
        refine ⟨ξ, Set.Ioo_subset_Icc_self (hsub' hξ_mem), ?_⟩
        rw [iteratedDeriv_succ']
        exact hξ_zero
    have hex1 : ∀ i : Fin (n + 1),
        ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv Φ c = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hx (Fin.castSucc_lt_succ (i := i))
      have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Icc (x 0) (x (Fin.last (n + 1))) :=
        fun s hs => ⟨le_trans (hx.monotone (Fin.zero_le _)) hs.1,
          le_trans hs.2 (hx.monotone (Fin.le_last _))⟩
      have hcont : ContinuousOn Φ (Set.Icc (x i.castSucc) (x i.succ)) :=
        (hΦ_smooth.mono hsub).continuousOn
      obtain ⟨c, hc, hder⟩ := exists_deriv_eq_zero hlt hcont (by rw [hΦ_zero, hΦ_zero])
      exact ⟨c, hc, hder⟩
    choose x1 hx1_mem hx1_zero using hex1
    have hx1_mono : StrictMono x1 := by
      intro i j hij
      have h1 := (hx1_mem i).2
      have h2 : x i.succ ≤ x j.castSucc :=
        hx.monotone (show i.succ ≤ j.castSucc by exact Nat.succ_le_of_lt hij)
      have h3 := (hx1_mem j).1
      linarith
    have hx1_sub : Set.Icc (x1 0) (x1 (Fin.last n)) ⊆ Set.Ioo (x 0) (x (Fin.last (n + 1))) := by
      intro s hs
      have h0 := (hx1_mem 0).1
      have hL : x1 (Fin.last n) < x (Fin.last (n + 1)) := by
        simpa [Fin.succ_last] using (hx1_mem (Fin.last n)).2
      exact ⟨lt_of_lt_of_le h0 hs.1, lt_of_le_of_lt hs.2 hL⟩
    have hdΦ_sm : ContDiffOn ℝ n (deriv Φ) (Set.Icc (x1 0) (x1 (Fin.last n))) :=
      ((hΦ_smooth.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_cast)).mono hx1_sub
    obtain ⟨ξ0, hξ0_mem, hξ0_zero⟩ := hrolle n (deriv Φ) x1 hx1_mono hdΦ_sm hx1_zero
    have hξ0_open : ξ0 ∈ Set.Ioo (x 0) (x (Fin.last (n + 1))) := hx1_sub hξ0_mem
    have hΦ_eq0 : iteratedDeriv (n + 1) Φ ξ0 = 0 := by
      rw [iteratedDeriv_succ']; exact hξ0_zero
    have hdegP : P.natDegree ≤ n := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h3 : ∑ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (xInit j)).natDegree ≤
          ∑ _j ∈ Finset.univ.erase i, 1 :=
        Finset.sum_le_sum fun j _ => by rw [Polynomial.natDegree_X_sub_C]
      refine h3.trans ?_
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hω_monic : ω.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hω_deg : ω.natDegree = n + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp
    have hP_iter0 : iteratedDeriv (n + 1) (fun t => P.eval t) ξ0 = 0 := by
      rw [iteratedDeriv_poly_eval, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hdegP),
        Polynomial.eval_zero]
    have hω_iter : iteratedDeriv (n + 1) (fun t => ω.eval t) ξ0 = (Nat.factorial (n + 1) : ℝ) := by
      rw [iteratedDeriv_poly_eval, ← hω_deg, iterate_derivative_monic ω hω_monic,
        Polynomial.eval_C, hω_deg]
    have hF_at : ContDiffAt ℝ (n + 1) F ξ0 :=
      hF.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξ0_open) Set.Ioo_subset_Icc_self)
    have hP_at : ContDiffAt ℝ (n + 1) (fun t => P.eval t) ξ0 := (poly_contDiff (n + 1) P).contDiffAt
    have hω_at : ContDiffAt ℝ (n + 1) (fun t => K * ω.eval t) ξ0 :=
      (contDiff_const.mul (poly_contDiff (n + 1) ω)).contDiffAt
    have hsplit :
        iteratedDeriv (n + 1) Φ ξ0 =
          iteratedDeriv (n + 1) F ξ0 - iteratedDeriv (n + 1) (fun t => P.eval t) ξ0 -
            K * iteratedDeriv (n + 1) (fun t => ω.eval t) ξ0 := by
      have h1 : iteratedDeriv (n + 1) (fun t => F t - P.eval t - K * ω.eval t) ξ0 =
          iteratedDeriv (n + 1) (fun t => F t - P.eval t) ξ0 -
            iteratedDeriv (n + 1) (fun t => K * ω.eval t) ξ0 :=
        iteratedDeriv_sub (hF_at.sub hP_at) hω_at
      have h2 : iteratedDeriv (n + 1) (fun t => F t - P.eval t) ξ0 =
          iteratedDeriv (n + 1) F ξ0 - iteratedDeriv (n + 1) (fun t => P.eval t) ξ0 :=
        iteratedDeriv_sub hF_at hP_at
      have h3 : iteratedDeriv (n + 1) (fun t => K * ω.eval t) ξ0 =
          K * iteratedDeriv (n + 1) (fun t => ω.eval t) ξ0 :=
        iteratedDeriv_const_mul K (poly_contDiff (n + 1) ω).contDiffAt
      rw [h1, h2, h3]
    rw [hsplit, hP_iter0, hω_iter, sub_zero] at hΦ_eq0
    have hfac_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
    refine ⟨ξ0, Set.Ioo_subset_Icc_self hξ0_open, ?_⟩
    exact (eq_div_iff hfac_ne).mpr (by linarith)

private lemma iteratedDeriv_rpow (α : ℝ) :
    ∀ (m : ℕ) (t : ℝ), 0 < t →
      iteratedDeriv m (fun s : ℝ => s ^ α) t =
        (∏ j ∈ Finset.range m, (α - (j : ℝ))) * t ^ (α - (m : ℝ)) := by
  intro m
  induction m with
  | zero => intro t _; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have heq : deriv (iteratedDeriv m (fun s : ℝ => s ^ α)) t =
        deriv (fun s => (∏ j ∈ Finset.range m, (α - (j : ℝ))) * s ^ (α - (m : ℝ))) t := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact ih s hs
    rw [heq]
    have hd : HasDerivAt
        (fun s => (∏ j ∈ Finset.range m, (α - (j : ℝ))) * s ^ (α - (m : ℝ)))
        ((∏ j ∈ Finset.range m, (α - (j : ℝ))) * ((α - (m : ℝ)) * t ^ ((α - (m : ℝ)) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul _
    rw [hd.deriv, Finset.prod_range_succ]
    push_cast
    ring_nf

private lemma divDiff_pow_zero_or_one {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℝ) (hx : StrictMono x) :
    (∀ d : ℕ, d < r - 1 → uniformDivDiff (fun t => t ^ d) x = 0) ∧
    (uniformDivDiff (fun t => t ^ (r - 1)) x = 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · intro d hd
    have hsm : ContDiffOn ℝ n (fun t : ℝ => t ^ d) (Set.Icc (x 0) (x (Fin.last n))) :=
      (contDiff_id.pow d).contDiffOn
    obtain ⟨ξ, -, hξ⟩ := uniformDivDiff_eq_iteratedDeriv n (fun t : ℝ => t ^ d) x hx hsm
    have heqf : (fun t : ℝ => t ^ d) = (fun t : ℝ => (Polynomial.X ^ d : Polynomial ℝ).eval t) :=
      funext (by simp)
    rw [hξ, heqf, iteratedDeriv_poly_eval]
    have hdeg : (Polynomial.X ^ d : Polynomial ℝ).natDegree < n := by
      rw [Polynomial.natDegree_X_pow]; exact hd
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, zero_div]
  · have hsm : ContDiffOn ℝ n (fun t : ℝ => t ^ n) (Set.Icc (x 0) (x (Fin.last n))) :=
      (contDiff_id.pow n).contDiffOn
    obtain ⟨ξ, -, hξ⟩ := uniformDivDiff_eq_iteratedDeriv n (fun t : ℝ => t ^ n) x hx hsm
    have heqf : (fun t : ℝ => t ^ n) = (fun t : ℝ => (Polynomial.X ^ n : Polynomial ℝ).eval t) :=
      funext (by simp)
    rw [hξ, heqf, iteratedDeriv_poly_eval, iterate_derivative_X_pow_eq n, Polynomial.eval_C,
      div_self (by positivity)]

private lemma divDiff_exponent_gt {r : ℕ} (hr : 2 ≤ r) {a α β : ℝ} (ha : a ≠ 0)
    (hsum : α + β = (r : ℝ) + 1)
    (htend : ∀ c : Fin r → ℝ, (∀ i, 0 < c i) → StrictMono c →
      Filter.Tendsto
        (fun ε : ℝ => uniformDivDiff (fun t => a * (1 - t) ^ β * t ^ α) (fun i => ε * c i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ((r - 1 : ℕ) : ℝ) < α := by
  by_contra hle
  push Not at hle
  set c : Fin r → ℝ := fun i => ((i.val + 1 : ℕ) : ℝ)
  have hc_pos : ∀ i : Fin r, 0 < c i := fun i => by dsimp [c]; positivity
  have hc_mono : StrictMono c := fun i j hij => by
    dsimp [c]; exact_mod_cast Nat.add_lt_add_right hij 1
  have hlim := htend c hc_pos hc_mono
  by_cases hint : ∃ m : ℕ, m ≤ r - 2 ∧ α = (m : ℝ)
  · rcases hint with ⟨m, hm_le, rfl⟩
    set bNat : ℕ := r + 1 - m
    have hb_eq : β = (bNat : ℝ) := by
      have : m ≤ r + 1 := by omega
      dsimp [bNat]
      rw [Nat.cast_sub this]
      push_cast
      linarith
    have hexp_F : ∀ t : ℝ, a * (1 - t) ^ β * t ^ (m : ℝ) =
        ∑ j ∈ Finset.range (bNat + 1),
          (a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ)) * t ^ (m + j) := by
      intro t
      rw [hb_eq, Real.rpow_natCast, Real.rpow_natCast]
      have hbin : (1 - t) ^ bNat =
          ∑ j ∈ Finset.range (bNat + 1), (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ) * t ^ j := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
        ring
      rw [hbin, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    have hpow_dd : ∀ (d : ℕ) (ε : ℝ), ε ≠ 0 →
        uniformDivDiff (fun t => t ^ d) (fun i => ε * c i) =
          ε ^ d / ε ^ (r - 1) * uniformDivDiff (fun t => t ^ d) c := by
      intro d ε hε
      unfold uniformDivDiff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [mul_pow, piProd_scale]
      have hne : ε ^ (r - 1) ≠ 0 := pow_ne_zero _ hε
      field_simp [hne]
    have hlim_val :
        Filter.Tendsto
          (fun ε : ℝ => uniformDivDiff (fun t => a * (1 - t) ^ β * t ^ (m : ℝ)) (fun i => ε * c i))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (a * (-1 : ℝ) ^ (r - 1 - m) * (Nat.choose bNat (r - 1 - m) : ℝ))) := by
      have hev :
          (fun ε : ℝ => uniformDivDiff (fun t => a * (1 - t) ^ β * t ^ (m : ℝ)) (fun i => ε * c i))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun ε : ℝ => ∑ j ∈ Finset.range (bNat + 1),
            (a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ)) *
              (if m + j < r - 1 then 0
               else if m + j = r - 1 then 1
               else ε ^ (m + j - (r - 1)) * uniformDivDiff (fun t => t ^ (m + j)) c)) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεne : ε ≠ 0 := ne_of_gt hε
        unfold uniformDivDiff
        simp_rw [hexp_F, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfact :
            ∑ i : Fin r,
              a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ) * (ε * c i) ^ (m + j) /
                piProd (fun k => ε * c k) i =
            (a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ)) *
              uniformDivDiff (fun t => t ^ (m + j)) (fun i => ε * c i) := by
          unfold uniformDivDiff
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfact, hpow_dd (m + j) ε hεne]
        congr 1
        have hdd := divDiff_pow_zero_or_one (by omega : 1 ≤ r) c hc_mono
        split_ifs with hlt heq
        · rw [hdd.1 (m + j) hlt, mul_zero]
        · rw [heq, hdd.2, mul_one, div_self (pow_ne_zero _ hεne)]
        · have hgt : r - 1 < m + j := by omega
          rw [div_eq_mul_inv, ← pow_sub₀ ε hεne (le_of_lt hgt)]
          rfl
      refine Filter.Tendsto.congr' hev.symm ?_
      have hterm_lim : ∀ j ∈ Finset.range (bNat + 1),
          Filter.Tendsto
            (fun ε : ℝ =>
              (a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ)) *
                (if m + j < r - 1 then 0
                 else if m + j = r - 1 then 1
                 else ε ^ (m + j - (r - 1)) * uniformDivDiff (fun t => t ^ (m + j)) c))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (if j = r - 1 - m then a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ) else 0)) := by
        intro j _
        by_cases hlt : m + j < r - 1
        · have hne : j ≠ r - 1 - m := by omega
          simp [hlt, hne]
        · by_cases heq : m + j = r - 1
          · have hjeq : j = r - 1 - m := by omega
            have hlt' : ¬ (m + j < r - 1) := hlt
            rw [ite_eq_left_iff.mpr (fun hc => absurd hjeq hc)]
            have hfun : (fun ε : ℝ =>
                a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ) *
                  (if m + j < r - 1 then 0 else if m + j = r - 1 then 1 else
                    ε ^ (m + j - (r - 1)) * uniformDivDiff (fun t => t ^ (m + j)) c)) =
                fun _ => a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ) := by
              ext ε; simp [heq]
            rw [hfun]
            exact tendsto_const_nhds
          · have hne : j ≠ r - 1 - m := by omega
            have hpos_exp : 0 < m + j - (r - 1) := by omega
            simp only [hlt, ↓reduceIte, heq, hne]
            have h0 : Filter.Tendsto (fun ε : ℝ => ε ^ (m + j - (r - 1)))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ (m + j - (r - 1)))) :=
              ((continuous_pow _).tendsto 0).mono_left nhdsWithin_le_nhds
            rw [zero_pow (by omega)] at h0
            have h1 := (h0.mul_const (uniformDivDiff (fun t => t ^ (m + j)) c)).const_mul
              (a * (-1 : ℝ) ^ j * (Nat.choose bNat j : ℝ))
            simpa using h1
      have hsum_lim := tendsto_finsetSum (Finset.range (bNat + 1)) hterm_lim
      have hmem_j : r - 1 - m ∈ Finset.range (bNat + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq' (Finset.range (bNat + 1)) (r - 1 - m)] at hsum_lim
      simpa [hmem_j] using hsum_lim
    have heq0 : a * (-1 : ℝ) ^ (r - 1 - m) * (Nat.choose bNat (r - 1 - m) : ℝ) = 0 :=
      tendsto_nhds_unique hlim_val hlim
    have hch_pos : 0 < Nat.choose bNat (r - 1 - m) := Nat.choose_pos (by omega)
    have hne0 : a * (-1 : ℝ) ^ (r - 1 - m) * (Nat.choose bNat (r - 1 - m) : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ (by norm_num))) (by positivity)
    exact hne0 heq0
  · have hprod_ne : ∏ j ∈ Finset.range (r - 1), (α - (j : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [Finset.mem_range] at hj
      intro h0
      exact hint ⟨j, by omega, by linarith⟩
    have hdd_ne : uniformDivDiff (fun t => t ^ α) c ≠ 0 := by
      obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
      have hsm : ContDiffOn ℝ n (fun t : ℝ => t ^ α) (Set.Icc (c 0) (c (Fin.last n))) :=
        ContDiffOn.rpow_const_of_ne contDiffOn_id (fun t ht => by linarith [hc_pos 0, ht.1])
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := uniformDivDiff_eq_iteratedDeriv n (fun t : ℝ => t ^ α) c hc_mono hsm
      have hξ_pos : 0 < ξ := lt_of_lt_of_le (hc_pos 0) hξ_mem.1
      rw [hξ_eq, iteratedDeriv_rpow α n ξ hξ_pos]
      simp only [Nat.add_sub_cancel] at hprod_ne
      exact div_ne_zero (mul_ne_zero hprod_ne (ne_of_gt (Real.rpow_pos_of_pos hξ_pos _)))
        (by positivity)
    set L : ℝ := a * uniformDivDiff (fun t => t ^ α) c
    have hL_ne : L ≠ 0 := mul_ne_zero ha hdd_ne
    set G : ℝ → ℝ := fun ε =>
      ∑ i : Fin r, a * (1 - ε * c i) ^ β * (c i) ^ α / piProd c i
    have hG_lim : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have hterm : ∀ i : Fin r,
          Filter.Tendsto (fun ε : ℝ => a * (1 - ε * c i) ^ β * (c i) ^ α / piProd c i)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (a * (c i) ^ α / piProd c i)) := by
        intro i
        have h1 : Filter.Tendsto (fun ε : ℝ => 1 - ε * c i) (nhds 0) (nhds 1) := by
          simpa using (by fun_prop : Continuous fun ε : ℝ => (1 : ℝ) - ε * c i).tendsto 0
        have h2 : Filter.Tendsto (fun ε : ℝ => (1 - ε * c i) ^ β) (nhds 0) (nhds ((1 : ℝ) ^ β)) :=
          (Real.continuousAt_rpow_const (1 : ℝ) β (Or.inl one_ne_zero)).tendsto.comp h1
        rw [Real.one_rpow] at h2
        simpa using (((h2.const_mul a).mul_const ((c i) ^ α)).div_const (piProd c i)).mono_left
          nhdsWithin_le_nhds
      have hsum_t := tendsto_finsetSum Finset.univ fun i _ => hterm i
      have hLeq : ∑ i : Fin r, a * (c i) ^ α / piProd c i = L := by
        dsimp [L, uniformDivDiff]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rwa [hLeq] at hsum_t
    have hG_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), |L| / 2 < |G ε| :=
      hG_lim.abs.eventually (lt_mem_nhds (by have := abs_pos.mpr hL_ne; linarith))
    have hF_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |uniformDivDiff (fun t => a * (1 - t) ^ β * t ^ α) (fun i => ε * c i)| < |L| / 2 := by
      have hcont := hlim.abs
      rw [abs_zero] at hcont
      exact hcont.eventually (gt_mem_nhds (by have := abs_pos.mpr hL_ne; linarith))
    have hIoo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < 1 :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds one_pos))
    obtain ⟨ε, ⟨hGε, hFε⟩, ⟨hε0, hε1⟩⟩ := ((hG_ev.and hF_ev).and hIoo).exists
    have hfact_ε :
        uniformDivDiff (fun t => a * (1 - t) ^ β * t ^ α) (fun i => ε * c i) =
          ε ^ (α - ((r - 1 : ℕ) : ℝ)) * G ε := by
      unfold uniformDivDiff G
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [Real.mul_rpow (le_of_lt hε0) (le_of_lt (hc_pos i)), piProd_scale,
        Real.rpow_sub hε0, Real.rpow_natCast]
      have hne : ε ^ (r - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hε0)
      field_simp [hne]
    have hexp_ge1 : 1 ≤ ε ^ (α - ((r - 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 (le_of_lt hε1) (by linarith)
    rw [hfact_ε, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε0 _)] at hFε
    have hge : |G ε| ≤ ε ^ (α - ((r - 1 : ℕ) : ℝ)) * |G ε| :=
      le_mul_of_one_le_left (abs_nonneg _) hexp_ge1
    linarith

private lemma trapezoid_remainder (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (hlt : ρ₁ < ρ₂)
    (hF : ∀ t ∈ Set.Icc ρ₁ ρ₂, ContDiffAt ℝ 3 F t) :
    ∃ ξ ∈ Set.Ioo ρ₁ ρ₂, rmax2CurvEig F ρ₁ ρ₂ = iteratedDeriv 3 F ξ / 24 := by
  set K : ℝ := 2 * rmax2CurvEig F ρ₁ ρ₂
  have hdiff_ne : ρ₁ - ρ₂ ≠ 0 := by linarith
  have hK_eq : K * (ρ₁ - ρ₂) ^ 3 = ((ρ₁ - ρ₂) / 2) * (deriv F ρ₁ + deriv F ρ₂) - (F ρ₁ - F ρ₂) := by
    dsimp [K, rmax2CurvEig]
    have hpow : (ρ₁ - ρ₂) ^ 3 ≠ 0 := pow_ne_zero 3 hdiff_ne
    field_simp [hpow]
  set ϕ : ℝ → ℝ := fun t =>
    ((t - ρ₂) / 2) * (deriv F t + deriv F ρ₂) - (F t - F ρ₂) - K * (t - ρ₂) ^ 3
  set ϕ₁ : ℝ → ℝ := fun t =>
    ((t - ρ₂) / 2) * deriv (deriv F) t - (1 / 2 : ℝ) * (deriv F t - deriv F ρ₂) -
      3 * K * (t - ρ₂) ^ 2
  have hF_d1 : ∀ t ∈ Set.Icc ρ₁ ρ₂, HasDerivAt F (deriv F t) t := fun t ht =>
    ((hF t ht).of_le (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
  have hF_d2 : ∀ t ∈ Set.Icc ρ₁ ρ₂, HasDerivAt (deriv F) (deriv (deriv F) t) t := fun t ht =>
    ((contDiffAt_deriv_of_le (hF t ht) (by norm_num : 2 + 1 ≤ 3)).of_le (by norm_num)).differentiableAt
      one_ne_zero |>.hasDerivAt
  have hF_d3 : ∀ t ∈ Set.Icc ρ₁ ρ₂, HasDerivAt (deriv (deriv F)) (iteratedDeriv 3 F t) t := by
    intro t ht
    have h2 : ContDiffAt ℝ 2 (deriv F) t := contDiffAt_deriv_of_le (hF t ht) (by norm_num)
    have h1 : ContDiffAt ℝ 1 (deriv (deriv F)) t := contDiffAt_deriv_of_le h2 (by norm_num)
    have hd := (h1.differentiableAt one_ne_zero).hasDerivAt
    have heq : deriv (deriv (deriv F)) t = iteratedDeriv 3 F t := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact hd.congr_deriv heq
  have hϕ_deriv : ∀ t ∈ Set.Icc ρ₁ ρ₂, HasDerivAt ϕ (ϕ₁ t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => (s - ρ₂) / 2) (1 / 2) t :=
      (((hasDerivAt_id t).fun_sub (hasDerivAt_const t ρ₂)).div_const 2).congr_deriv (by ring)
    have hsum : HasDerivAt (fun s : ℝ => deriv F s + deriv F ρ₂) (deriv (deriv F) t) t :=
      ((hF_d2 t ht).fun_add (hasDerivAt_const t (deriv F ρ₂))).congr_deriv (by ring)
    have hprod := hlin.fun_mul hsum
    have hFsub : HasDerivAt (fun s : ℝ => F s - F ρ₂) (deriv F t) t :=
      ((hF_d1 t ht).fun_sub (hasDerivAt_const t (F ρ₂))).congr_deriv (by ring)
    have hcub : HasDerivAt (fun s : ℝ => K * (s - ρ₂) ^ 3) (3 * K * (t - ρ₂) ^ 2) t := by
      have hbase : HasDerivAt (fun s : ℝ => s - ρ₂) 1 t :=
        ((hasDerivAt_id t).fun_sub (hasDerivAt_const t ρ₂)).congr_deriv (by ring)
      exact ((hbase.pow 3).const_mul K).congr_deriv (by ring)
    exact ((hprod.fun_sub hFsub).fun_sub hcub).congr_deriv (by dsimp [ϕ₁]; ring)
  have hϕ₁_deriv : ∀ t ∈ Set.Icc ρ₁ ρ₂,
      HasDerivAt ϕ₁ ((t - ρ₂) * ((1 / 2 : ℝ) * iteratedDeriv 3 F t - 6 * K)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => (s - ρ₂) / 2) (1 / 2) t :=
      (((hasDerivAt_id t).fun_sub (hasDerivAt_const t ρ₂)).div_const 2).congr_deriv (by ring)
    have hprod := hlin.fun_mul (hF_d3 t ht)
    have hmid : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (deriv F s - deriv F ρ₂))
        ((1 / 2 : ℝ) * deriv (deriv F) t) t :=
      (((hF_d2 t ht).fun_sub (hasDerivAt_const t (deriv F ρ₂))).const_mul (1 / 2 : ℝ)).congr_deriv
        (by ring)
    have hsq : HasDerivAt (fun s : ℝ => 3 * K * (s - ρ₂) ^ 2) (6 * K * (t - ρ₂)) t := by
      have hbase : HasDerivAt (fun s : ℝ => s - ρ₂) 1 t :=
        ((hasDerivAt_id t).fun_sub (hasDerivAt_const t ρ₂)).congr_deriv (by ring)
      exact ((hbase.pow 2).const_mul (3 * K)).congr_deriv (by ring)
    exact ((hprod.fun_sub hmid).fun_sub hsq).congr_deriv (by ring)
  have hϕ_ρ₁ : ϕ ρ₁ = 0 := by dsimp [ϕ]; linarith [hK_eq]
  have hϕ_ρ₂ : ϕ ρ₂ = 0 := by simp [ϕ]
  have hϕ_cont : ContinuousOn ϕ (Set.Icc ρ₁ ρ₂) := fun t ht =>
    (hϕ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hc₁_der⟩ := exists_deriv_eq_zero hlt hϕ_cont (by rw [hϕ_ρ₁, hϕ_ρ₂])
  have hϕ₁_c₁ : ϕ₁ c₁ = 0 := by
    rw [← (hϕ_deriv c₁ (Set.Ioo_subset_Icc_self hc₁)).deriv]; exact hc₁_der
  have hϕ₁_ρ₂ : ϕ₁ ρ₂ = 0 := by simp [ϕ₁]
  have hsub2 : Set.Icc c₁ ρ₂ ⊆ Set.Icc ρ₁ ρ₂ := fun s hs => ⟨le_trans (le_of_lt hc₁.1) hs.1, hs.2⟩
  have hϕ₁_cont : ContinuousOn ϕ₁ (Set.Icc c₁ ρ₂) := fun t ht =>
    (hϕ₁_deriv t (hsub2 ht)).continuousAt.continuousWithinAt
  obtain ⟨c₂, hc₂, hc₂_der⟩ := exists_deriv_eq_zero hc₁.2 hϕ₁_cont (by rw [hϕ₁_c₁, hϕ₁_ρ₂])
  have hc₂_in : c₂ ∈ Set.Ioo ρ₁ ρ₂ := ⟨lt_trans hc₁.1 hc₂.1, hc₂.2⟩
  have hc₂_eq : (c₂ - ρ₂) * ((1 / 2 : ℝ) * iteratedDeriv 3 F c₂ - 6 * K) = 0 := by
    rw [← (hϕ₁_deriv c₂ (Set.Ioo_subset_Icc_self hc₂_in)).deriv]; exact hc₂_der
  have hc₂_ne : c₂ - ρ₂ ≠ 0 := by linarith [hc₂.2]
  have hzero := (mul_eq_zero.mp hc₂_eq).resolve_left hc₂_ne
  refine ⟨c₂, hc₂_in, ?_⟩
  dsimp [K] at hzero
  linarith

private lemma lcProfile2_iteratedDeriv3 (a C : ℝ) :
    let Q₂ : ℝ → ℝ := fun t => (3 + C) * (2 + C) - (12 + 4 * C) * t + 6 * t ^ 2
    let Q₃ : ℝ → ℝ := fun t =>
      (C + 2) * t * Q₂ t + (1 + C) * (1 - t) * Q₂ t + t * (1 - t) * (-(12 + 4 * C) + 12 * t)
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (lcProfile a C 2) t ∧
      iteratedDeriv 3 (lcProfile a C 2) t = a * (1 - t) ^ (-C - 3) * t ^ C * Q₃ t := by
  intro Q₂ Q₃ t ht
  have hsm_all : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (lcProfile a C 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs.1
    have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
    unfold lcProfile
    have h1 : ContDiffAt ℝ 3 (fun u : ℝ => (1 - u) ^ (-C)) s :=
      ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hs1)
    have h2 : ContDiffAt ℝ 3 (fun u : ℝ => u ^ (1 + (2 : ℝ) + C)) s :=
      contDiffAt_id.rpow_const_of_ne hs0
    exact (contDiffAt_const.mul h1).mul h2
  have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (lcProfile a C 2)
        (a * (1 - s) ^ (-C - 1) * s ^ (2 + C) * ((3 + C) - 3 * s)) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) ^ (-C)) ((-C) * (1 - s) ^ (-C - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs1))).comp s
        (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring))
    have h2 : HasDerivAt (fun u : ℝ => u ^ (1 + (2 : ℝ) + C))
        ((1 + (2 : ℝ) + C) * s ^ ((1 + (2 : ℝ) + C) - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs0))
    have hmul := (h1.const_mul a).fun_mul h2
    have hr1 : (1 - s) ^ (-C) = (1 - s) ^ (-C - 1) * (1 - s) := by
      rw [← Real.rpow_add_one (ne_of_gt hs1)]; ring_nf
    have hr2 : s ^ (1 + (2 : ℝ) + C) = s ^ (2 + C) * s := by
      rw [← Real.rpow_add_one (ne_of_gt hs0)]; ring_nf
    have hr3 : s ^ (1 + (2 : ℝ) + C - 1) = s ^ (2 + C) := by ring_nf
    refine hmul.congr_deriv ?_
    rw [hr1, hr2, hr3]
    ring
  have hd2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => a * (1 - u) ^ (-C - 1) * u ^ (2 + C) * ((3 + C) - 3 * u))
        (a * (1 - s) ^ (-C - 2) * s ^ (1 + C) * Q₂ s) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) ^ (-C - 1))
        ((-C - 1) * (1 - s) ^ (-C - 1 - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs1))).comp s
        (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring))
    have h2 : HasDerivAt (fun u : ℝ => u ^ (2 + C)) ((2 + C) * s ^ (2 + C - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs0))
    have h3 : HasDerivAt (fun u : ℝ => (3 + C) - 3 * u) (-3) s :=
      ((hasDerivAt_const s (3 + C)).fun_sub ((hasDerivAt_id s).const_mul 3)).congr_deriv (by ring)
    have hmul := ((h1.const_mul a).fun_mul h2).fun_mul h3
    have hr1 : (1 - s) ^ (-C - 1) = (1 - s) ^ (-C - 2) * (1 - s) := by
      rw [← Real.rpow_add_one (ne_of_gt hs1)]; ring_nf
    have hr1' : (1 - s) ^ (-C - 1 - 1) = (1 - s) ^ (-C - 2) := by ring_nf
    have hr2 : s ^ (2 + C) = s ^ (1 + C) * s := by
      rw [← Real.rpow_add_one (ne_of_gt hs0)]; ring_nf
    have hr2' : s ^ (2 + C - 1) = s ^ (1 + C) := by ring_nf
    refine hmul.congr_deriv ?_
    rw [hr1, hr1', hr2, hr2']
    dsimp [Q₂]
    ring
  have hd3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => a * (1 - u) ^ (-C - 2) * u ^ (1 + C) * Q₂ u)
        (a * (1 - s) ^ (-C - 3) * s ^ C * Q₃ s) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) ^ (-C - 2))
        ((-C - 2) * (1 - s) ^ (-C - 2 - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs1))).comp s
        (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring))
    have h2 : HasDerivAt (fun u : ℝ => u ^ (1 + C)) ((1 + C) * s ^ (1 + C - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs0))
    have h3 : HasDerivAt Q₂ (-(12 + 4 * C) + 12 * s) s := by
      have ha' := hasDerivAt_const s ((3 + C) * (2 + C))
      have hb' := (hasDerivAt_id s).const_mul (12 + 4 * C)
      have hc' : HasDerivAt (fun u : ℝ => 6 * u ^ 2) (12 * s) s :=
        (((hasDerivAt_id s).pow 2).const_mul (6 : ℝ)).congr_deriv (by dsimp; ring)
      exact ((ha'.fun_sub hb').fun_add hc').congr_deriv (by ring)
    have hmul := ((h1.const_mul a).fun_mul h2).fun_mul h3
    have hr1 : (1 - s) ^ (-C - 2) = (1 - s) ^ (-C - 3) * (1 - s) := by
      rw [← Real.rpow_add_one (ne_of_gt hs1)]; ring_nf
    have hr1' : (1 - s) ^ (-C - 2 - 1) = (1 - s) ^ (-C - 3) := by ring_nf
    have hr2 : s ^ (1 + C) = s ^ C * s := by
      rw [← Real.rpow_add_one (ne_of_gt hs0)]; ring_nf
    have hr2' : s ^ (1 + C - 1) = s ^ C := by ring_nf
    refine hmul.congr_deriv ?_
    rw [hr1, hr1', hr2, hr2']
    dsimp [Q₃]
    ring
  refine ⟨hsm_all t ht, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have heq2 : deriv (deriv (lcProfile a C 2)) =ᶠ[nhds t]
      fun u => a * (1 - u) ^ (-C - 2) * u ^ (1 + C) * Q₂ u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hloc : deriv (lcProfile a C 2) =ᶠ[nhds s]
        fun u => a * (1 - u) ^ (-C - 1) * u ^ (2 + C) * ((3 + C) - 3 * u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact (hd1 u hu).deriv
    rw [hloc.deriv_eq, (hd2 s hs).deriv]
  rw [heq2.deriv_eq, (hd3 t ht).deriv]

/-- Proof of Section 5.1 (`r_max ≥ 2` elimination: ODE integration, constant equality,
divided-difference exponent bounds, exact `r_max = 2` Gaussian curvature, trapezoid
remainder, and `F'''` blowup). -/
theorem section_5_1_divided_difference_and_rmax2_blowup :
    section_5_1_divided_difference_and_rmax2_blowup_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lc_ode_integration
  · exact constants_equal_of_bdd
  · intro r a C hr ha h0 h1
    have hgt0 : ((r - 1 : ℕ) : ℝ) < 1 + (r : ℝ) + C := by
      refine divDiff_exponent_gt (α := 1 + (r : ℝ) + C) (β := -C) hr ha (by ring) ?_
      intro c hc hm
      exact h0 c hc hm
    have hgt1 : ((r - 1 : ℕ) : ℝ) < -C := by
      refine divDiff_exponent_gt (α := -C) (β := 1 + (r : ℝ) + C) hr ha (by ring) ?_
      intro c hc hm
      have hrew :
          (fun ε : ℝ => uniformDivDiff (fun t => a * (1 - t) ^ (1 + (r : ℝ) + C) * t ^ (-C))
            (fun i => ε * c i)) =
          (fun ε : ℝ => (-1 : ℝ) ^ (r - 1) *
            uniformDivDiff (lcProfile a C r) (fun i => 1 - ε * c (Fin.rev i))) := by
        ext ε
        unfold uniformDivDiff lcProfile
        rw [Finset.mul_sum]
        refine (Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) fun i _ => ?_).symm
        rw [piProd_one_sub_rev]
        have h1sub : 1 - (1 - ε * c (Fin.rev i)) = ε * c (Fin.rev i) := by ring
        rw [h1sub]
        have hsign : (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r - 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hsign_ne : (-1 : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        dsimp [Fin.revPerm]
        field_simp [hsign_ne]
      rw [hrew]
      simpa using (h1 c hc hm).const_mul ((-1 : ℝ) ^ (r - 1))
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hr_cast] at hgt0 hgt1
    have hC1 : -2 < C := by linarith
    have hC2 : C < 1 - (r : ℝ) := by linarith
    have hr3 : (r : ℝ) < 3 := by linarith
    have hr_lt3 : r < 3 := by exact_mod_cast hr3
    exact ⟨hC1, hC2, by omega⟩
  · intro F ρ₁ ρ₂ hne hF1 hF2
    dsimp [diagMetricNegGaussCurv, rmax2CurvEig]
    have hsub : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub, hF1, hF2]
    ring
  · exact trapezoid_remainder
  · intro a C ha hC1 hC2 B
    set Q₂ : ℝ → ℝ := fun t => (3 + C) * (2 + C) - (12 + 4 * C) * t + 6 * t ^ 2
    set Q₃ : ℝ → ℝ := fun t =>
      (C + 2) * t * Q₂ t + (1 + C) * (1 - t) * Q₂ t + t * (1 - t) * (-(12 + 4 * C) + 12 * t)
    set c0 : ℝ := a * ((1 + C) * ((3 + C) * (2 + C)))
    have hc0_ne : c0 ≠ 0 := by
      dsimp [c0]
      have h1 : 1 + C ≠ 0 := by linarith
      have h2 : 2 + C ≠ 0 := by linarith
      have h3 : 3 + C ≠ 0 := by linarith
      exact mul_ne_zero ha (mul_ne_zero h1 (mul_ne_zero h3 h2))
    set pre : ℝ → ℝ := fun t => a * (1 - t) ^ (-C - 3) * Q₃ t
    have hpre_lim : Filter.Tendsto pre (nhds 0) (nhds c0) := by
      have h1 : ContinuousAt (fun t : ℝ => (1 - t) ^ (-C - 3)) 0 :=
        (Real.continuousAt_rpow_const (1 - 0 : ℝ) (-C - 3) (Or.inl (by norm_num))).comp
          (continuous_const.sub continuous_id).continuousAt
      have hQ₂_c : Continuous Q₂ := by dsimp [Q₂]; fun_prop
      have hQ₃_c : Continuous Q₃ := by dsimp [Q₃]; fun_prop
      have htot : Filter.Tendsto pre (nhds 0) (nhds (a * (1 - (0 : ℝ)) ^ (-C - 3) * Q₃ 0)) :=
        (((continuousAt_const (y := a)).mul h1).mul hQ₃_c.continuousAt).tendsto
      have hval : a * (1 - (0 : ℝ)) ^ (-C - 3) * Q₃ 0 = c0 := by
        dsimp [Q₃, Q₂, c0]
        simp [Real.one_rpow]
      rwa [hval] at htot
    have hpre_ev : ∀ᶠ t : ℝ in nhds 0, |c0| / 2 < |pre t| :=
      hpre_lim.abs.eventually (lt_mem_nhds (by have := abs_pos.mpr hc0_ne; linarith))
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp hpre_ev
    set M : ℝ := max 1 (48 * (|B| + 1) / |c0|)
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    set δ2 : ℝ := M ^ (1 / C)
    have hδ2_pos : 0 < δ2 := Real.rpow_pos_of_pos hM_pos _
    set δ : ℝ := min (1 / 2) (min δ1 δ2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min hδ1_pos hδ2_pos)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le1 : δ ≤ δ1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ δ2 := le_trans (min_le_right _ _) (min_le_right _ _)
    set ρ₁ : ℝ := δ / 3
    set ρ₂ : ℝ := 2 * δ / 3
    have hρ1_pos : 0 < ρ₁ := by dsimp [ρ₁]; linarith
    have hρ12 : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
    have hρ2_lt1 : ρ₂ < 1 := by dsimp [ρ₂]; linarith
    have hF_cc : ∀ t ∈ Set.Icc ρ₁ ρ₂, ContDiffAt ℝ 3 (lcProfile a C 2) t := fun t ht =>
      (lcProfile2_iteratedDeriv3 a C t ⟨lt_of_lt_of_le hρ1_pos ht.1, lt_of_le_of_lt ht.2 hρ2_lt1⟩).1
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := trapezoid_remainder (lcProfile a C 2) ρ₁ ρ₂ hρ12 hF_cc
    have hξ_pos : 0 < ξ := lt_trans hρ1_pos hξ_mem.1
    have hξ_ltδ : ξ < δ := by dsimp [ρ₂] at hξ_mem; linarith [hξ_mem.2]
    have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ_pos, by linarith⟩
    have hiter3 := (lcProfile2_iteratedDeriv3 a C ξ hξ_Ioo).2
    have hpre_ξ : |c0| / 2 < |pre ξ| := by
      apply hδ1
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]
      exact lt_of_lt_of_le hξ_ltδ hδ_le1
    have hξC_gt : M < ξ ^ C := by
      have hlt2 : ξ < δ2 := lt_of_lt_of_le hξ_ltδ hδ_le2
      have hCneg : C < 0 := by linarith
      have h1 : δ2 ^ C < ξ ^ C := Real.rpow_lt_rpow_of_neg hξ_pos hlt2 hCneg
      have hδ2C : δ2 ^ C = M := by
        dsimp [δ2]
        rw [← Real.rpow_mul (le_of_lt hM_pos), one_div_mul_cancel (ne_of_lt hCneg), Real.rpow_one]
      rwa [hδ2C] at h1
    refine ⟨ρ₁, ρ₂, hρ1_pos, hρ12, hρ2_lt1, ?_⟩
    rw [hξ_eq, hiter3]
    have hrew : a * (1 - ξ) ^ (-C - 3) * ξ ^ C * Q₃ ξ = pre ξ * ξ ^ C := by
      dsimp [pre]; ring
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
      abs_of_pos (Real.rpow_pos_of_pos hξ_pos C)]
    have hc0_pos : 0 < |c0| := abs_pos.mpr hc0_ne
    have hM_ge : 48 * (|B| + 1) / |c0| ≤ M := le_max_right _ _
    have hprod_gt : (|c0| / 2) * M < |pre ξ| * ξ ^ C :=
      mul_lt_mul'' hpre_ξ hξC_gt (by positivity) (le_of_lt hM_pos)
    have hcalc : (|c0| / 2) * (48 * (|B| + 1) / |c0|) = 24 * (|B| + 1) := by
      field_simp [ne_of_gt hc0_pos]; ring
    have hge24 : 24 * (|B| + 1) ≤ (|c0| / 2) * M := by
      rw [← hcalc]
      exact mul_le_mul_of_nonneg_left hM_ge (by positivity)
    have hB_le : B ≤ |B| := le_abs_self B
    linarith

end ProjectiveLO.Proofs

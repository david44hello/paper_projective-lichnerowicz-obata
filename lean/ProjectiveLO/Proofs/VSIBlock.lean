-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Proof of Proposition 6.1 (All-Orders VSI Obstruction, Smooth Base, `∇Λ`, and `k = 4` Weyl Tensor)
-/

namespace ProjectiveLO.Proofs

open scoped Matrix ContDiff
open ProjectiveLO.VSIBlock
open ProjectiveLO.Paper

section VSIHelpers

private theorem eq_zero_of_self_eq_add_self {M : Type*} [AddCommGroup M] {x : M}
    (h : x = x + x) : x = 0 := by
  have h1 : x + 0 = x + x := by simpa using h
  exact (add_left_cancel h1).symm

private theorem smul_eq_C_mul {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (c : ℝ) (q : VSIRing k R) :
    c • q = MvPolynomial.C (c • (1 : R)) * q := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ R (VSIRing k R),
    MvPolynomial.algebraMap_eq, Algebra.smul_def, mul_one]

private theorem C_smul_eq {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (c : ℝ) (r : R) :
    MvPolynomial.C (σ := Fin (k - 2)) (c • r) = c • MvPolynomial.C (σ := Fin (k - 2)) r := by
  rw [smul_eq_C_mul, ← MvPolynomial.C_mul, smul_mul_assoc, one_mul]

private theorem wb_add (a b : ℕ) :
    ((a : ℕ) : WithBot ℕ) + ((b : ℕ) : WithBot ℕ) = ((a + b : ℕ) : WithBot ℕ) := rfl

/-! ### Part 1: Differential algebra of `mapCoeffDeriv`, `eFrame`, and `weightedDeg` -/

private theorem mapCoeffDeriv_monomial {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (m : Fin (k - 2) →₀ ℕ) (r : R) :
    mapCoeffDeriv (k := k) d (MvPolynomial.monomial m r) = MvPolynomial.monomial m (d r) := by
  classical
  unfold mapCoeffDeriv
  by_cases hr : r = 0
  · subst hr; simp
  · rw [MvPolynomial.support_monomial]
    simp [hr, MvPolynomial.coeff_monomial]

private theorem mapCoeffDeriv_C {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (r : R) :
    mapCoeffDeriv (k := k) d (MvPolynomial.C r) = MvPolynomial.C (d r) := by
  rw [← MvPolynomial.monomial_zero', mapCoeffDeriv_monomial, MvPolynomial.monomial_zero']

private theorem mapCoeffDeriv_X {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (hd : ∀ a b : R, d (a * b) = d a * b + a * d b) (j : Fin (k - 2)) :
    mapCoeffDeriv (k := k) d (MvPolynomial.X j) = 0 := by
  have hd1 : d 1 = 0 := eq_zero_of_self_eq_add_self (by simpa using hd 1 1)
  rw [MvPolynomial.X, mapCoeffDeriv_monomial, hd1, map_zero]

private theorem mapCoeffDeriv_coeff {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (p : VSIRing k R) (m : Fin (k - 2) →₀ ℕ) :
    (mapCoeffDeriv d p).coeff m = d (p.coeff m) := by
  classical
  unfold mapCoeffDeriv
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

private theorem mapCoeffDeriv_add {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (p q : VSIRing k R) :
    mapCoeffDeriv d (p + q) = mapCoeffDeriv d p + mapCoeffDeriv d q := by
  ext m
  simp [mapCoeffDeriv_coeff, map_add]

private theorem mapCoeffDeriv_mul {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (hd : ∀ a b : R, d (a * b) = d a * b + a * d b) (p q : VSIRing k R) :
    mapCoeffDeriv d (p * q) = mapCoeffDeriv d p * q + p * mapCoeffDeriv d q := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro m a
    refine MvPolynomial.induction_on' q ?_ ?_
    · intro n b
      rw [MvPolynomial.monomial_mul_monomial, mapCoeffDeriv_monomial, mapCoeffDeriv_monomial,
        mapCoeffDeriv_monomial, hd a b, map_add, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial]
    · intro q₁ q₂ h1 h2
      rw [mul_add, mapCoeffDeriv_add, h1, h2, mapCoeffDeriv_add, mul_add, mul_add]
      ring
  · intro p₁ p₂ h1 h2
    rw [add_mul, mapCoeffDeriv_add, h1, h2, mapCoeffDeriv_add, add_mul, add_mul]
    ring

private theorem dY_invDelta {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) :
    B.dY B.invDelta = -(((k - 1 : ℕ) : ℝ) • (B.invDelta * B.invDelta)) := by
  have hd1 : B.dY 1 = 0 := eq_zero_of_self_eq_add_self (by simpa using B.dY_mul 1 1)
  have h := B.dY_mul B.delta B.invDelta
  rw [B.delta_mul_inv, hd1, B.dY_delta] at h
  have h2 := congrArg (fun x => B.invDelta * x) h.symm
  simp only [mul_zero, mul_add, smul_mul_assoc, one_mul] at h2
  have h3 : B.invDelta * (B.delta * B.dY B.invDelta) = B.dY B.invDelta := by
    rw [← mul_assoc, mul_comm B.invDelta B.delta, B.delta_mul_inv, one_mul]
  rw [h3, mul_smul_comm] at h2
  exact eq_neg_of_add_eq_zero_right h2

private theorem eFrame_add {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p q : VSIRing k R) :
    eFrame k B i (p + q) = eFrame k B i p + eFrame k B i q := by
  unfold eFrame
  split_ifs
  · exact map_add _ p q
  · exact mapCoeffDeriv_add B.dY p q
  · rw [mapCoeffDeriv_add]
    have hsum :
        (∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ (p + q))
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY (p + q))) =
        (∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p)
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY p)) +
        (∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ q)
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [map_add, mul_add, smul_add]
      · rw [mapCoeffDeriv_add, mul_add, smul_add]
    rw [hsum]; ring

private theorem eFrame_zero {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) : eFrame k B i 0 = 0 :=
  eq_zero_of_self_eq_add_self (by simpa using eFrame_add B i 0 0)

private theorem eFrame_sub {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p q : VSIRing k R) :
    eFrame k B i (p - q) = eFrame k B i p - eFrame k B i q := by
  have h := eFrame_add B i (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem eFrame_neg {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p : VSIRing k R) :
    eFrame k B i (-p) = -eFrame k B i p := by
  have h := eFrame_sub B i 0 p
  simpa [eFrame_zero] using h

private theorem eFrame_mul {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p q : VSIRing k R) :
    eFrame k B i (p * q) = eFrame k B i p * q + p * eFrame k B i q := by
  unfold eFrame
  split_ifs
  · rw [Derivation.leibniz]; ring
  · exact mapCoeffDeriv_mul B.dY B.dY_mul p q
  · rw [mapCoeffDeriv_mul B.dRho B.dRho_mul]
    have hsum :
        (∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ (p * q))
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY (p * q))) =
        (∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p)
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY p)) * q +
        p * (∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ q)
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY q)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, smul_add,
          smul_mul_assoc, mul_smul_comm]
        rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
        ring
      · rw [mapCoeffDeriv_mul B.dY B.dY_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
        rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
        ring
    rw [hsum]; ring

private theorem eFrame_one {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) : eFrame k B i 1 = 0 :=
  eq_zero_of_self_eq_add_self (by simpa using eFrame_mul B i 1 1)

private theorem eFrame_C {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (r : R) :
    eFrame k B i (MvPolynomial.C r) =
      if i.val < k - 2 then 0
      else if i.val = k - 2 then MvPolynomial.C (B.dY r)
      else MvPolynomial.C B.invDelta *
        (MvPolynomial.C (B.dRho r) -
          ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X ⟨k - 3, by omega⟩ * MvPolynomial.C (B.dY r))) := by
  unfold eFrame
  by_cases h1 : i.val < k - 2
  · simp [h1]
  · by_cases h2 : i.val = k - 2
    · simp [h2, mapCoeffDeriv_C]
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mapCoeffDeriv_C]
      congr 1; congr 1
      let lastJ : Fin (k - 2) := ⟨k - 3, by omega⟩
      rw [Finset.sum_eq_single lastJ]
      · have hnot : ¬ (lastJ.val + 1 < k - 2) := by simp [lastJ]; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
      · intro j _ hjne
        have hlt : j.val + 1 < k - 2 := by
          have := j.isLt
          have : j.val ≠ k - 3 := fun h => hjne (Fin.ext h)
          omega
        simp [hlt]
      · intro h; exact absurd (Finset.mem_univ lastJ) h

private theorem eFrame_X {k : ℕ} (_hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (j : Fin (k - 2)) :
    eFrame k B i (MvPolynomial.X j) =
      if i.val < k - 2 then (if i.val = j.val then 1 else 0)
      else if i.val = k - 2 then 0
      else if hj0 : 0 < j.val then
        MvPolynomial.C B.invDelta * (-(((j.val : ℕ) : ℝ) • MvPolynomial.X ⟨j.val - 1, by omega⟩))
      else 0 := by
  unfold eFrame
  by_cases h1 : i.val < k - 2
  · simp only [h1, ↓reduceDIte, ↓reduceIte, MvPolynomial.pderiv_X]
    by_cases hij : i.val = j.val
    · have heq : (⟨i.val, h1⟩ : Fin (k - 2)) = j := Fin.ext hij
      simp [hij]
    · have hne : (⟨i.val, h1⟩ : Fin (k - 2)) ≠ j := fun h => hij (congrArg Fin.val h)
      simp [hij, hne]
  · by_cases h2 : i.val = k - 2
    · simp [h2, mapCoeffDeriv_X B.dY B.dY_mul j]
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mapCoeffDeriv_X B.dRho B.dRho_mul j]
      by_cases hj0 : 0 < j.val
      · rw [dite_eq_left_of_eq_true (eq_true hj0)]
        let prevJ : Fin (k - 2) := ⟨j.val - 1, by omega⟩
        have hsum :
            (∑ l : Fin (k - 2),
              if hl : l.val + 1 < k - 2 then
                ((l.val + 1 : ℕ) : ℝ) • (MvPolynomial.X l * MvPolynomial.pderiv ⟨l.val + 1, hl⟩ (MvPolynomial.X j))
              else
                ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X l * mapCoeffDeriv B.dY (MvPolynomial.X j))) =
            ((j.val : ℕ) : ℝ) • MvPolynomial.X prevJ := by
          rw [Finset.sum_eq_single prevJ]
          · have hlt : prevJ.val + 1 < k - 2 := by simp [prevJ]; omega
            have heq : (⟨prevJ.val + 1, hlt⟩ : Fin (k - 2)) = j := by ext; simp [prevJ]; omega
            have hval : prevJ.val + 1 = j.val := by simp [prevJ]; omega
            rw [dite_eq_left_of_eq_true (eq_true hlt), MvPolynomial.pderiv_X, heq]
            simp [hval]
          · intro l _ hlne
            split_ifs with hl
            · rw [MvPolynomial.pderiv_X]
              have hne : (⟨l.val + 1, hl⟩ : Fin (k - 2)) ≠ j := by
                intro h
                apply hlne
                ext
                have := congrArg Fin.val h
                simp [prevJ] at this ⊢; omega
              simp [hne]
            · simp [mapCoeffDeriv_X B.dY B.dY_mul j]
          · intro h; exact absurd (Finset.mem_univ prevJ) h
        rw [hsum, zero_sub]
      · rw [dite_eq_right_of_eq_false (eq_false hj0)]
        have hsum :
            (∑ l : Fin (k - 2),
              if hl : l.val + 1 < k - 2 then
                ((l.val + 1 : ℕ) : ℝ) • (MvPolynomial.X l * MvPolynomial.pderiv ⟨l.val + 1, hl⟩ (MvPolynomial.X j))
              else
                ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X l * mapCoeffDeriv B.dY (MvPolynomial.X j))) = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          split_ifs with hl
          · rw [MvPolynomial.pderiv_X]
            have hne : (⟨l.val + 1, hl⟩ : Fin (k - 2)) ≠ j := by
              intro h
              have := congrArg Fin.val h
              simp at this; omega
            simp [hne]
          · simp [mapCoeffDeriv_X B.dY B.dY_mul j]
        rw [hsum, sub_self, mul_zero]

private theorem eFrame_smul_C {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (c : ℝ) (p : VSIRing k R) :
    eFrame k B i (c • p) = c • eFrame k B i p := by
  have h0 : eFrame k B i (MvPolynomial.C (c • (1 : R))) = 0 := by
    have hd1_r : B.dRho 1 = 0 := eq_zero_of_self_eq_add_self (by simpa using B.dRho_mul 1 1)
    have hd1_y : B.dY 1 = 0 := eq_zero_of_self_eq_add_self (by simpa using B.dY_mul 1 1)
    unfold eFrame
    split_ifs
    · simp
    · rw [mapCoeffDeriv_C, map_smul, hd1_y, smul_zero, map_zero]
    · rw [mapCoeffDeriv_C, map_smul, hd1_r, smul_zero, map_zero]
      have hsum :
          (∑ j : Fin (k - 2),
            if hj : j.val + 1 < k - 2 then
              ((j.val + 1 : ℕ) : ℝ) •
                (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ (MvPolynomial.C (c • (1 : R))))
            else
              ((k - 2 : ℕ) : ℝ) •
                (MvPolynomial.X j * mapCoeffDeriv B.dY (MvPolynomial.C (c • (1 : R))))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs
        · simp
        · rw [mapCoeffDeriv_C, map_smul, hd1_y, smul_zero, map_zero, mul_zero, smul_zero]
      rw [hsum, sub_self, mul_zero]
  rw [smul_eq_C_mul c p, eFrame_mul, h0, zero_mul, zero_add, ← smul_eq_C_mul]

private theorem eFrame_bracket {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b : Fin k) (p : VSIRing k R) :
    eFrame k B a (eFrame k B b p) - eFrame k B b (eFrame k B a p) =
      ∑ c : Fin k, cStruct k B a b c * eFrame k B c p := by
  have hadd : ∀ p q,
      (eFrame k B a (eFrame k B b p) - eFrame k B b (eFrame k B a p) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c p) →
      (eFrame k B a (eFrame k B b q) - eFrame k B b (eFrame k B a q) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c q) →
      (eFrame k B a (eFrame k B b (p + q)) - eFrame k B b (eFrame k B a (p + q)) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c (p + q)) := by
    intro p q hp hq
    simp only [eFrame_add, mul_add, Finset.sum_add_distrib]
    rw [← hp, ← hq]; ring
  have hmul : ∀ p q,
      (eFrame k B a (eFrame k B b p) - eFrame k B b (eFrame k B a p) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c p) →
      (eFrame k B a (eFrame k B b q) - eFrame k B b (eFrame k B a q) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c q) →
      (eFrame k B a (eFrame k B b (p * q)) - eFrame k B b (eFrame k B a (p * q)) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c (p * q)) := by
    intro p q hp hq
    have hL :
        eFrame k B a (eFrame k B b (p * q)) - eFrame k B b (eFrame k B a (p * q)) =
          (eFrame k B a (eFrame k B b p) - eFrame k B b (eFrame k B a p)) * q +
          p * (eFrame k B a (eFrame k B b q) - eFrame k B b (eFrame k B a q)) := by
      simp only [eFrame_mul, eFrame_add]
      ring
    rw [hL, hp, hq]
    simp only [eFrame_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun c _ => by ring
  have hskew_c : ∀ x y c : Fin k, cStruct k B y x c = -cStruct k B x y c := by
    intro x y c
    unfold cStruct
    by_cases hx : x.val < k - 1
    · by_cases hy : y.val < k - 1
      · have hxne : x.val ≠ k - 1 := by omega
        have hyne : y.val ≠ k - 1 := by omega
        simp [hx, hy, hxne, hyne]
      · have hyeq : y.val = k - 1 := by omega
        have hxne : x.val ≠ k - 1 := by omega
        by_cases hc : c.val = x.val + 1
        · simp [hx, hyeq, hxne, hc, map_neg]
        · simp [hx, hyeq, hxne, hc]
    · have hxeq : x.val = k - 1 := by omega
      by_cases hy : y.val < k - 1
      · have hyne : y.val ≠ k - 1 := by omega
        by_cases hc : c.val = y.val + 1
        · simp [hy, hxeq, hyne, hc, map_neg]
        · simp [hy, hxeq, hyne, hc]
      · have hyeq : y.val = k - 1 := by omega
        simp [hxeq, hyeq]
  have hbase_lt : ∀ (a b : Fin k), a.val < k - 1 → b.val = k - 1 →
      (∀ r : R, eFrame k B a (eFrame k B b (MvPolynomial.C r)) -
          eFrame k B b (eFrame k B a (MvPolynomial.C r)) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c (MvPolynomial.C r)) ∧
      (∀ j : Fin (k - 2), eFrame k B a (eFrame k B b (MvPolynomial.X j)) -
          eFrame k B b (eFrame k B a (MvPolynomial.X j)) =
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c (MvPolynomial.X j)) := by
    intro a b ha hb
    have hsum_rhs : ∀ q : VSIRing k R,
        ∑ c : Fin k, cStruct k B a b c * eFrame k B c q =
          MvPolynomial.C (-(((a.val + 1 : ℕ) : ℝ) • B.invDelta)) *
            eFrame k B ⟨a.val + 1, by omega⟩ q := by
      intro q
      rw [Finset.sum_eq_single ⟨a.val + 1, by omega⟩]
      · simp [cStruct, ha, hb]
      · intro c _ hcne
        have hcval : c.val ≠ a.val + 1 := fun h => hcne (Fin.ext h)
        simp [cStruct, ha, hb, hcval, show a.val ≠ k - 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · intro r
      rw [hsum_rhs]
      have hb1 : ¬ (b.val < k - 2) := by omega
      have hb2 : b.val ≠ k - 2 := by omega
      by_cases ha1 : a.val < k - 2
      · rw [eFrame_C hk B b r, eFrame_C hk B a r]
        simp only [hb1, hb2, ha1, ↓reduceIte, eFrame_zero, sub_zero]
        rw [eFrame_mul, eFrame_C hk B a B.invDelta]
        simp only [ha1, ↓reduceIte, zero_mul, zero_add]
        rw [eFrame_sub, eFrame_C hk B a (B.dRho r)]
        simp only [ha1, ↓reduceIte, zero_sub]
        rw [eFrame_smul_C, eFrame_mul, eFrame_C hk B a (B.dY r)]
        simp only [ha1, ↓reduceIte, mul_zero, add_zero]
        rw [eFrame_X hk B a ⟨k - 3, by omega⟩]
        simp only [ha1, ↓reduceIte]
        by_cases ha_last : a.val = k - 3
        · rw [eFrame_C hk B ⟨a.val + 1, by omega⟩ r]
          simp only [ha_last, ↓reduceIte, one_mul,
            show k - 3 + 1 = k - 2 by omega, lt_irrefl]
          rw [map_neg, C_smul_eq, smul_eq_C_mul, smul_eq_C_mul]
          ring
        · have hsucc_lt : a.val + 1 < k - 2 := by omega
          rw [eFrame_C hk B ⟨a.val + 1, by omega⟩ r]
          simp [hsucc_lt, ha_last]
      · have ha_eq : a.val = k - 2 := by omega
        have hsucc_not1 : ¬ (a.val + 1 < k - 2) := by omega
        have hsucc_not2 : a.val + 1 ≠ k - 2 := by omega
        rw [eFrame_C hk B b r, eFrame_C hk B a r, eFrame_C hk B ⟨a.val + 1, by omega⟩ r]
        simp only [hb1, hb2, ha1, hsucc_not1, hsucc_not2, ↓reduceIte]
        simp only [ha_eq, ↓reduceIte]
        rw [eFrame_C hk B b (B.dY r)]
        simp only [hb1, hb2, ↓reduceIte]
        rw [eFrame_mul, eFrame_C hk B a B.invDelta]
        simp only [ha1, ↓reduceIte]
        simp only [ha_eq, ↓reduceIte]
        rw [eFrame_sub, eFrame_C hk B a (B.dRho r)]
        simp only [ha1, ↓reduceIte]
        simp only [ha_eq, ↓reduceIte]
        rw [eFrame_smul_C, eFrame_mul, eFrame_X hk B a ⟨k - 3, by omega⟩]
        simp only [ha1, ↓reduceIte]
        simp only [ha_eq, ↓reduceIte, zero_mul, zero_add]
        rw [eFrame_C hk B a (B.dY r)]
        simp only [ha1, ↓reduceIte]
        simp only [ha_eq, ↓reduceIte, B.comm r, dY_invDelta B, show k - 2 + 1 = k - 1 by omega]
        rw [map_neg, map_neg, C_smul_eq, C_smul_eq, MvPolynomial.C_mul]
        simp only [smul_eq_C_mul]
        ring
    · intro j
      rw [hsum_rhs]
      have hb1 : ¬ (b.val < k - 2) := by omega
      have hb2 : b.val ≠ k - 2 := by omega
      by_cases ha1 : a.val < k - 2
      · rw [eFrame_X hk B b j, eFrame_X hk B a j]
        simp only [hb1, hb2, ha1, ↓reduceIte]
        have hba : eFrame k B b (if a.val = j.val then 1 else 0) = 0 := by
          split_ifs <;> [exact eFrame_one B b; exact eFrame_zero B b]
        rw [hba, sub_zero]
        by_cases hj0 : 0 < j.val
        · rw [dite_eq_left_of_eq_true (eq_true hj0)]
          rw [eFrame_mul, eFrame_C hk B a B.invDelta]
          simp only [ha1, ↓reduceIte, zero_mul, zero_add]
          rw [eFrame_neg, eFrame_smul_C, eFrame_X hk B a ⟨j.val - 1, by omega⟩]
          simp only [ha1, ↓reduceIte]
          by_cases ha_last : a.val + 1 < k - 2
          · rw [eFrame_X hk B ⟨a.val + 1, by omega⟩ j]
            simp only [ha_last, ↓reduceIte, show a.val = j.val - 1 ↔ a.val + 1 = j.val by omega]
            by_cases heq : a.val + 1 = j.val
            · simp only [heq, ↓reduceIte]
              rw [show (j.val : ℝ) = ((a.val + 1 : ℕ) : ℝ) by exact_mod_cast heq.symm]
              rw [map_neg, C_smul_eq, smul_eq_C_mul, smul_eq_C_mul]
              ring
            · simp [heq]
          · have hnot : ¬ (a.val = j.val - 1) := by omega
            have hsucc_eq : a.val + 1 = k - 2 := by omega
            rw [eFrame_X hk B ⟨a.val + 1, by omega⟩ j]
            simp [hsucc_eq, hnot]
        · rw [dite_eq_right_of_eq_false (eq_false hj0), eFrame_zero]
          by_cases ha_last : a.val + 1 < k - 2
          · rw [eFrame_X hk B ⟨a.val + 1, by omega⟩ j]
            have hne : a.val + 1 ≠ j.val := by omega
            simp [ha_last, hne]
          · have hsucc_eq : a.val + 1 = k - 2 := by omega
            rw [eFrame_X hk B ⟨a.val + 1, by omega⟩ j]
            simp [hsucc_eq]
      · have ha_eq : a.val = k - 2 := by omega
        have hsucc_not1 : ¬ (a.val + 1 < k - 2) := by omega
        have hsucc_not2 : a.val + 1 ≠ k - 2 := by omega
        rw [eFrame_X hk B b j, eFrame_X hk B a j, eFrame_X hk B ⟨a.val + 1, by omega⟩ j]
        simp only [hb1, hb2, ha1, hsucc_not1, hsucc_not2, ↓reduceIte]
        simp only [ha_eq, ↓reduceIte, eFrame_zero, sub_zero]
        by_cases hj0 : 0 < j.val
        · rw [dite_eq_left_of_eq_true (eq_true hj0)]
          rw [eFrame_mul, eFrame_C hk B a B.invDelta]
          simp only [ha1, ↓reduceIte]
          simp only [ha_eq, ↓reduceIte, dY_invDelta B]
          rw [eFrame_neg, eFrame_smul_C, eFrame_X hk B a ⟨j.val - 1, by omega⟩]
          simp only [ha1, ↓reduceIte]
          simp only [ha_eq, ↓reduceIte, smul_zero, neg_zero, mul_zero, add_zero,
            show k - 2 + 1 = k - 1 by omega]
          rw [map_neg, map_neg, C_smul_eq, C_smul_eq, MvPolynomial.C_mul]
          simp only [smul_eq_C_mul]
          ring
        · rw [dite_eq_right_of_eq_false (eq_false hj0), eFrame_zero, mul_zero]
  have hbase_comm : ∀ (a b : Fin k), a.val < k - 1 → b.val < k - 1 →
      (∀ r : R, eFrame k B a (eFrame k B b (MvPolynomial.C r)) -
          eFrame k B b (eFrame k B a (MvPolynomial.C r)) = 0) ∧
      (∀ j : Fin (k - 2), eFrame k B a (eFrame k B b (MvPolynomial.X j)) -
          eFrame k B b (eFrame k B a (MvPolynomial.X j)) = 0) := by
    intro a b ha hb
    constructor
    · intro r
      by_cases ha1 : a.val < k - 2 <;> by_cases hb1 : b.val < k - 2
      · simp [eFrame_C hk B, ha1, hb1, eFrame_zero]
      · have hbeq : b.val = k - 2 := by omega
        simp [eFrame_C hk B, ha1, hbeq, eFrame_zero]
      · have haeq : a.val = k - 2 := by omega
        simp [eFrame_C hk B, hb1, haeq, eFrame_zero]
      · have haeq : a.val = k - 2 := by omega
        have hbeq : b.val = k - 2 := by omega
        simp [eFrame_C hk B, haeq, hbeq]
    · intro j
      by_cases ha1 : a.val < k - 2 <;> by_cases hb1 : b.val < k - 2
      · rw [eFrame_X hk B b j, eFrame_X hk B a j]
        simp only [hb1, ha1, ↓reduceIte]
        split_ifs <;> simp [eFrame_zero, eFrame_one]
      · have hbeq : b.val = k - 2 := by omega
        rw [eFrame_X hk B b j, eFrame_X hk B a j]
        simp only [hbeq, ha1, ↓reduceIte, lt_irrefl]
        split_ifs <;> simp [eFrame_zero, eFrame_one]
      · have haeq : a.val = k - 2 := by omega
        rw [eFrame_X hk B b j, eFrame_X hk B a j]
        simp only [hb1, haeq, ↓reduceIte, lt_irrefl]
        split_ifs <;> simp [eFrame_zero, eFrame_one]
      · have haeq : a.val = k - 2 := by omega
        have hbeq : b.val = k - 2 := by omega
        simp [eFrame_X hk B, haeq, hbeq, eFrame_zero]
  refine MvPolynomial.induction_on p ?_ hadd ?_
  · intro r
    by_cases ha : a.val < k - 1
    · by_cases hb : b.val < k - 1
      · rw [(hbase_comm a b ha hb).1 r]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        have ha' : a.val ≠ k - 1 := by omega
        have hb' : b.val ≠ k - 1 := by omega
        simp [cStruct, ha', hb']
      · exact (hbase_lt a b ha (by omega)).1 r
    · by_cases hb : b.val < k - 1
      · have h := (hbase_lt b a hb (by omega)).1 r
        have hrhs : ∑ c : Fin k, cStruct k B a b c * eFrame k B c (MvPolynomial.C r) =
            -(∑ c : Fin k, cStruct k B b a c * eFrame k B c (MvPolynomial.C r)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hskew_c b a c, neg_mul]
        rw [hrhs, ← h]; ring
      · have hab : a = b := Fin.ext (by omega)
        subst hab
        rw [sub_self]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [cStruct, ha]
  · intro q j hq
    refine hmul q (MvPolynomial.X j) hq ?_
    by_cases ha : a.val < k - 1
    · by_cases hb : b.val < k - 1
      · rw [(hbase_comm a b ha hb).2 j]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        have ha' : a.val ≠ k - 1 := by omega
        have hb' : b.val ≠ k - 1 := by omega
        simp [cStruct, ha', hb']
      · exact (hbase_lt a b ha (by omega)).2 j
    · by_cases hb : b.val < k - 1
      · have h := (hbase_lt b a hb (by omega)).2 j
        have hrhs : ∑ c : Fin k, cStruct k B a b c * eFrame k B c (MvPolynomial.X j) =
            -(∑ c : Fin k, cStruct k B b a c * eFrame k B c (MvPolynomial.X j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hskew_c b a c, neg_mul]
        rw [hrhs, ← h]; ring
      · have hab : a = b := Fin.ext (by omega)
        subst hab
        rw [sub_self]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [cStruct, ha]

/-! ### Part 2: Torsion-freeness and metric compatibility of `vsiGamma` -/

private theorem vsiGamma_torsion_free {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) :
    vsiGamma k B a b c - vsiGamma k B b a c = cStruct k B a b c := by
  unfold vsiGamma cStruct
  by_cases ha : a.val < k - 1 <;> by_cases hb : b.val < k - 1
  · have ha' : a.val ≠ k - 1 := by omega
    have hb' : b.val ≠ k - 1 := by omega
    simp only [ha, hb, ha', hb', and_true, and_false, false_and, ↓reduceIte]
    by_cases hsum : a.val + b.val + 2 = k ∧ c.val = 0
    · have hsum' : b.val + a.val + 2 = k ∧ c.val = 0 := ⟨by omega, hsum.2⟩
      simp [hsum, hsum']
    · have hsum' : ¬ (b.val + a.val + 2 = k ∧ c.val = 0) := by omega
      simp [hsum, hsum']
  · have ha' : a.val ≠ k - 1 := by omega
    have hbeq : b.val = k - 1 := by omega
    simp only [ha, hb, ha', and_true, and_false, false_and, ↓reduceIte]
    simp only [hbeq, true_and, ↓reduceIte]
    by_cases hc : c.val = a.val + 1
    · simp only [hc, ↓reduceIte]
      rw [← map_sub, ← sub_smul]
      congr 1
      have hsc : -((k : ℝ) / 2) - (2 * ((a.val : ℝ) + 1) - (k : ℝ)) / 2 = -((a.val + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [← neg_smul, hsc]
    · simp [hc]
  · have haeq : a.val = k - 1 := by omega
    have hb' : b.val ≠ k - 1 := by omega
    simp only [ha, hb, hb', and_true, and_false, false_and, ↓reduceIte]
    simp only [haeq, true_and, ↓reduceIte]
    by_cases hc : c.val = b.val + 1
    · simp only [hc, ↓reduceIte]
      rw [← map_sub, ← sub_smul]
      congr 1
      have hsc : (2 * ((b.val : ℝ) + 1) - (k : ℝ)) / 2 - -((k : ℝ) / 2) = ((b.val + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hsc]
    · simp [hc]
  · have haeq : a.val = k - 1 := by omega
    have hbeq : b.val = k - 1 := by omega
    simp [haeq, hbeq]

private theorem vsiGammaLow_eval {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) :
    vsiGammaLow k B a b c = vsiGamma k B a b ⟨k - 1 - c.val, by omega⟩ := by
  unfold vsiGammaLow
  rw [Finset.sum_eq_single ⟨k - 1 - c.val, by omega⟩]
  · have h1 : h1Mat k ⟨k - 1 - c.val, by omega⟩ c = 1 := by
      unfold h1Mat; simp [show k - 1 - c.val + c.val + 1 = k by omega]
    rw [h1, one_smul, map_one, mul_one]
  · intro d _ hdne
    have h0 : h1Mat k d c = 0 := by
      unfold h1Mat
      have : d.val + c.val + 1 ≠ k := by
        intro h; apply hdne; ext; simp; omega
      simp [this]
    rw [h0, zero_smul, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem vsiGamma_metric_compat {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) :
    vsiGammaLow k B a b c + vsiGammaLow k B a c b = 0 := by
  rw [vsiGammaLow_eval, vsiGammaLow_eval]
  unfold vsiGamma
  by_cases ha : a.val < k - 1
  · by_cases hb : b.val < k - 1 <;> by_cases hc : c.val < k - 1
    · have hb' : b.val ≠ k - 1 := by omega
      have hc' : c.val ≠ k - 1 := by omega
      have h1 : k - 1 - c.val ≠ 0 := by omega
      have h2 : k - 1 - b.val ≠ 0 := by omega
      simp [ha, hb, hc, h1, h2]
    · have hceq : c.val = k - 1 := by omega
      have hb' : b.val ≠ k - 1 := by omega
      have hc0 : k - 1 - c.val = 0 := by omega
      have hiff : a.val + b.val + 2 = k ↔ k - 1 - b.val = a.val + 1 := by omega
      simp only [ha, hb, hceq, and_true, ↓reduceIte, lt_irrefl, and_false]
      by_cases hcond : a.val + b.val + 2 = k
      · have hcond' : k - 1 - b.val = a.val + 1 := hiff.mp hcond
        simp [hcond, hcond', neg_smul]
      · have hcond' : k - 1 - b.val ≠ a.val + 1 := fun h => hcond (hiff.mpr h)
        simp [hcond, hcond']
    · have hbeq : b.val = k - 1 := by omega
      have hc' : c.val ≠ k - 1 := by omega
      have hb0 : k - 1 - b.val = 0 := by omega
      have hiff : a.val + c.val + 2 = k ↔ k - 1 - c.val = a.val + 1 := by omega
      simp only [ha, hc, hbeq, and_true, ↓reduceIte, lt_irrefl, and_false]
      by_cases hcond : a.val + c.val + 2 = k
      · have hcond' : k - 1 - c.val = a.val + 1 := hiff.mp hcond
        simp [hcond, hcond', neg_smul]
      · have hcond' : k - 1 - c.val ≠ a.val + 1 := fun h => hcond (hiff.mpr h)
        simp [hcond, hcond']
    · have hbeq : b.val = k - 1 := by omega
      have hceq : c.val = k - 1 := by omega
      simp [ha, hbeq, hceq]
  · have haeq : a.val = k - 1 := by omega
    by_cases hb : b.val < k - 1 <;> by_cases hc : c.val < k - 1
    · have hiff : k - 1 - c.val = b.val + 1 ↔ k - 1 - b.val = c.val + 1 := by omega
      simp only [ha, hb, hc, and_true, false_and, ↓reduceIte]
      simp only [haeq, ↓reduceIte]
      by_cases hcond : k - 1 - c.val = b.val + 1
      · have hcond' : k - 1 - b.val = c.val + 1 := hiff.mp hcond
        simp only [hcond, hcond', ↓reduceIte]
        rw [← map_add, ← add_smul]
        have hsum : ((2 * (b.val + 1) : ℝ) - (k : ℝ)) / 2 +
            ((2 * (c.val + 1) : ℝ) - (k : ℝ)) / 2 = 0 := by
          have hkbc : b.val + 1 + (c.val + 1) = k := by omega
          have hkbcR : (b.val : ℝ) + 1 + ((c.val : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hkbc
          linarith
        rw [hsum, zero_smul, map_zero]
      · have hcond' : k - 1 - b.val ≠ c.val + 1 := fun h => hcond (hiff.mpr h)
        simp [hcond, hcond']
    · have hceq : c.val = k - 1 := by omega
      simp [hb, haeq, hceq]
    · have hbeq : b.val = k - 1 := by omega
      simp [hc, haeq, hbeq]
    · simp [hb, hc, haeq]

/-! ### Part 3: Weighted coordinate degree `ν` and all-orders `∇^m R` induction -/

private def monoWeight (k : ℕ) (m : Fin (k - 2) →₀ ℕ) : ℕ :=
  ∑ j : Fin (k - 2), m j * (k - 2 - j.val)

private theorem monoWeight_zero (k : ℕ) : monoWeight k 0 = 0 := by
  simp [monoWeight]

private theorem monoWeight_add (k : ℕ) (m₁ m₂ : Fin (k - 2) →₀ ℕ) :
    monoWeight k (m₁ + m₂) = monoWeight k m₁ + monoWeight k m₂ := by
  unfold monoWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [add_mul]

private theorem monoWeight_single (k : ℕ) (j : Fin (k - 2)) :
    monoWeight k (Finsupp.single j 1) = k - 2 - j.val := by
  unfold monoWeight
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem weightedDeg_le_iff {k : ℕ} {R : Type*} [CommRing R] (p : VSIRing k R)
    (d : WithBot ℕ) :
    weightedDeg k p ≤ d ↔ ∀ m ∈ p.support, (monoWeight k m : WithBot ℕ) ≤ d := by
  unfold weightedDeg monoWeight
  exact Finset.sup_le_iff

private theorem weightedDeg_zero {k : ℕ} {R : Type*} [CommRing R] :
    weightedDeg k (0 : VSIRing k R) = ⊥ := by
  simp [weightedDeg]

private theorem weightedDeg_C_le {k : ℕ} {R : Type*} [CommRing R] (r : R) :
    weightedDeg k (MvPolynomial.C r) ≤ ((0 : ℕ) : WithBot ℕ) := by
  rw [weightedDeg_le_iff]
  intro m hm
  rw [← MvPolynomial.monomial_zero'] at hm
  have hm0 : m = 0 := by
    by_contra h
    have := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_monomial] at this
    simp [Ne.symm h] at this
  subst hm0
  simp [monoWeight_zero]

private theorem weightedDeg_add_le {k : ℕ} {R : Type*} [CommRing R]
    (p q : VSIRing k R) (d : WithBot ℕ) (hp : weightedDeg k p ≤ d) (hq : weightedDeg k q ≤ d) :
    weightedDeg k (p + q) ≤ d := by
  rw [weightedDeg_le_iff] at hp hq ⊢
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private theorem weightedDeg_neg {k : ℕ} {R : Type*} [CommRing R] (p : VSIRing k R) :
    weightedDeg k (-p) = weightedDeg k p := by
  unfold weightedDeg
  have h : (-p).support = p.support := by ext m; simp [MvPolynomial.mem_support_iff]
  rw [h]

private theorem weightedDeg_sub_le {k : ℕ} {R : Type*} [CommRing R]
    (p q : VSIRing k R) (d : WithBot ℕ) (hp : weightedDeg k p ≤ d) (hq : weightedDeg k q ≤ d) :
    weightedDeg k (p - q) ≤ d := by
  rw [sub_eq_add_neg]
  exact weightedDeg_add_le p (-q) d hp (by rw [weightedDeg_neg]; exact hq)

private theorem weightedDeg_sum_le {k : ℕ} {R : Type*} [CommRing R] {ι : Type}
    (s : Finset ι) (f : ι → VSIRing k R) (d : WithBot ℕ)
    (hf : ∀ i ∈ s, weightedDeg k (f i) ≤ d) :
    weightedDeg k (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedDeg_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact weightedDeg_add_le _ _ d (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem weightedDeg_add_shift_le {k : ℕ} {R : Type*} [CommRing R]
    (x y : VSIRing k R) (M N : ℕ)
    (hx : weightedDeg k x + (M : WithBot ℕ) ≤ (N : WithBot ℕ))
    (hy : weightedDeg k y + (M : WithBot ℕ) ≤ (N : WithBot ℕ)) :
    weightedDeg k (x + y) + (M : WithBot ℕ) ≤ (N : WithBot ℕ) := by
  have hle : weightedDeg k (x + y) ≤ max (weightedDeg k x) (weightedDeg k y) :=
    weightedDeg_add_le x y _ (le_max_left _ _) (le_max_right _ _)
  cases hxy : weightedDeg k (x + y) with
  | bot => simp
  | coe v =>
      rw [hxy] at hle
      rcases le_max_iff.mp hle with h1 | h2
      · exact le_trans (add_le_add_left h1 _) hx
      · exact le_trans (add_le_add_left h2 _) hy

private theorem weightedDeg_sub_shift_le {k : ℕ} {R : Type*} [CommRing R]
    (x y : VSIRing k R) (M N : ℕ)
    (hx : weightedDeg k x + (M : WithBot ℕ) ≤ (N : WithBot ℕ))
    (hy : weightedDeg k y + (M : WithBot ℕ) ≤ (N : WithBot ℕ)) :
    weightedDeg k (x - y) + (M : WithBot ℕ) ≤ (N : WithBot ℕ) := by
  rw [sub_eq_add_neg]
  exact weightedDeg_add_shift_le x (-y) M N hx (by rw [weightedDeg_neg]; exact hy)

private theorem weightedDeg_sum_shift_le {k : ℕ} {R : Type*} [CommRing R] {ι : Type}
    (s : Finset ι) (f : ι → VSIRing k R) (M N : ℕ)
    (hf : ∀ i ∈ s, weightedDeg k (f i) + (M : WithBot ℕ) ≤ (N : WithBot ℕ)) :
    weightedDeg k (∑ i ∈ s, f i) + (M : WithBot ℕ) ≤ (N : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedDeg_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact weightedDeg_add_shift_le _ _ M N (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem weightedDeg_mul_le {k : ℕ} {R : Type*} [CommRing R]
    (p q : VSIRing k R) :
    weightedDeg k (p * q) ≤ weightedDeg k p + weightedDeg k q := by
  rw [weightedDeg_le_iff]
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [monoWeight_add, ← wb_add]
  have h1 : (monoWeight k m₁ : WithBot ℕ) ≤ weightedDeg k p :=
    Finset.le_sup (f := fun m => (monoWeight k m : WithBot ℕ)) hm₁
  have h2 : (monoWeight k m₂ : WithBot ℕ) ≤ weightedDeg k q :=
    Finset.le_sup (f := fun m => (monoWeight k m : WithBot ℕ)) hm₂
  exact add_le_add h1 h2

private theorem weightedDeg_smul_le {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (c : ℝ) (p : VSIRing k R) :
    weightedDeg k (c • p) ≤ weightedDeg k p := by
  rw [weightedDeg_le_iff]
  intro m hm
  have hm' : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0, smul_zero] at hm; exact hm rfl
  exact Finset.le_sup (f := fun m => (monoWeight k m : WithBot ℕ)) hm'

private theorem weightedDeg_mapCoeffDeriv_le {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : R →ₗ[ℝ] R) (p : VSIRing k R) :
    weightedDeg k (mapCoeffDeriv d p) ≤ weightedDeg k p := by
  rw [weightedDeg_le_iff]
  intro m hm
  have hm' : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, mapCoeffDeriv_coeff] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0, map_zero] at hm; exact hm rfl
  exact Finset.le_sup (f := fun m => (monoWeight k m : WithBot ℕ)) hm'

private theorem weightedDeg_pderiv_add_le {k : ℕ} {R : Type*} [CommRing R]
    (j : Fin (k - 2)) (p : VSIRing k R) :
    weightedDeg k (MvPolynomial.pderiv j p) + ((k - 2 - j.val : ℕ) : WithBot ℕ) ≤
      weightedDeg k p := by
  by_cases h0 : MvPolynomial.pderiv j p = 0
  · rw [h0, weightedDeg_zero]; simp
  · have hsup : ∀ m ∈ (MvPolynomial.pderiv j p).support,
        (monoWeight k m : WithBot ℕ) + ((k - 2 - j.val : ℕ) : WithBot ℕ) ≤ weightedDeg k p := by
      intro m hm
      have hm' : m + Finsupp.single j 1 ∈ p.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        rw [MvPolynomial.mem_support_iff]
        intro hzero; rw [hzero, zero_mul] at hm; exact hm rfl
      have hle : (monoWeight k (m + Finsupp.single j 1) : WithBot ℕ) ≤ weightedDeg k p :=
        Finset.le_sup (f := fun m => (monoWeight k m : WithBot ℕ)) hm'
      rw [monoWeight_add, monoWeight_single, ← wb_add] at hle
      exact hle
    have hne : (MvPolynomial.pderiv j p).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr h0
    obtain ⟨m, hm, hmax⟩ :=
      Finset.exists_mem_eq_sup _ hne (fun m => (monoWeight k m : WithBot ℕ))
    change (MvPolynomial.pderiv j p).support.sup (fun m => (monoWeight k m : WithBot ℕ)) + _ ≤ _
    rw [hmax]
    exact hsup m hm

private theorem weightedDeg_X_mul_le {k : ℕ} {R : Type*} [CommRing R]
    (j : Fin (k - 2)) (p : VSIRing k R) :
    weightedDeg k (MvPolynomial.X j * p) ≤ weightedDeg k p + ((k - 2 - j.val : ℕ) : WithBot ℕ) := by
  have hX : weightedDeg k (MvPolynomial.X j : VSIRing k R) ≤ ((k - 2 - j.val : ℕ) : WithBot ℕ) := by
    rw [weightedDeg_le_iff]
    intro m hm
    rw [MvPolynomial.X] at hm
    have hmeq : m = Finsupp.single j 1 := by
      by_contra hne
      have := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_monomial] at this
      simp [Ne.symm hne] at this
    subst hmeq
    simp [monoWeight_single]
  calc
    weightedDeg k (MvPolynomial.X j * p)
        ≤ weightedDeg k (MvPolynomial.X j) + weightedDeg k p := weightedDeg_mul_le _ _
    _ ≤ ((k - 2 - j.val : ℕ) : WithBot ℕ) + weightedDeg k p := add_le_add_left hX _
    _ = weightedDeg k p + ((k - 2 - j.val : ℕ) : WithBot ℕ) := add_comm _ _

private theorem weightedDeg_eFrame_le {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (i : Fin k) (p : VSIRing k R) :
    weightedDeg k (eFrame k B i p) + ((k - 1 : ℕ) : WithBot ℕ) ≤
      weightedDeg k p + ((i.val + 1 : ℕ) : WithBot ℕ) := by
  unfold eFrame
  split_ifs with h1 h2
  · have h := weightedDeg_pderiv_add_le (⟨i.val, h1⟩ : Fin (k - 2)) p
    have hnat : (k - 2 - i.val) + (i.val + 1) = k - 1 := by omega
    calc
      weightedDeg k (MvPolynomial.pderiv ⟨i.val, h1⟩ p) + ((k - 1 : ℕ) : WithBot ℕ)
          = weightedDeg k (MvPolynomial.pderiv ⟨i.val, h1⟩ p) +
              (((k - 2 - i.val : ℕ) : WithBot ℕ) + ((i.val + 1 : ℕ) : WithBot ℕ)) := by
                rw [wb_add, hnat]
      _ = (weightedDeg k (MvPolynomial.pderiv ⟨i.val, h1⟩ p) + ((k - 2 - i.val : ℕ) : WithBot ℕ)) +
            ((i.val + 1 : ℕ) : WithBot ℕ) := (add_assoc _ _ _).symm
      _ ≤ weightedDeg k p + ((i.val + 1 : ℕ) : WithBot ℕ) := add_le_add_left h _
  · have heq : i.val + 1 = k - 1 := by omega
    rw [heq]
    exact add_le_add_left (weightedDeg_mapCoeffDeriv_le B.dY p) _
  · have heq : i.val + 1 = k := by omega
    rw [heq]
    let body : VSIRing k R :=
      mapCoeffDeriv B.dRho p -
        ∑ j : Fin (k - 2),
          if hj : j.val + 1 < k - 2 then
            ((j.val + 1 : ℕ) : ℝ) • (MvPolynomial.X j * MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p)
          else
            ((k - 2 : ℕ) : ℝ) • (MvPolynomial.X j * mapCoeffDeriv B.dY p)
    have hbody : weightedDeg k body ≤ weightedDeg k p + ((1 : ℕ) : WithBot ℕ) := by
      dsimp only [body]
      refine weightedDeg_sub_le _ _ _ ?_ ?_
      · calc
          weightedDeg k (mapCoeffDeriv B.dRho p) ≤ weightedDeg k p := weightedDeg_mapCoeffDeriv_le _ _
          _ ≤ weightedDeg k p + ((1 : ℕ) : WithBot ℕ) := by
                cases weightedDeg k p with
                | bot => simp
                | coe n =>
                    change ((n : ℕ) : WithBot ℕ) ≤ ((n + 1 : ℕ) : WithBot ℕ)
                    exact WithBot.coe_le_coe.mpr (Nat.le_add_right n 1)
      · refine weightedDeg_sum_le _ _ _ fun j _ => ?_
        split_ifs with hj
        · refine le_trans (weightedDeg_smul_le _ _) ?_
          refine le_trans (weightedDeg_X_mul_le j _) ?_
          have hpd := weightedDeg_pderiv_add_le (⟨j.val + 1, hj⟩ : Fin (k - 2)) p
          have hnat : k - 2 - j.val = (k - 2 - (j.val + 1)) + 1 := by omega
          calc
            weightedDeg k (MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p) + ((k - 2 - j.val : ℕ) : WithBot ℕ)
                = (weightedDeg k (MvPolynomial.pderiv ⟨j.val + 1, hj⟩ p) +
                    ((k - 2 - (j.val + 1) : ℕ) : WithBot ℕ)) + ((1 : ℕ) : WithBot ℕ) := by
                      rw [add_assoc, wb_add, ← hnat]
            _ ≤ weightedDeg k p + ((1 : ℕ) : WithBot ℕ) := add_le_add_left hpd _
        · refine le_trans (weightedDeg_smul_le _ _) ?_
          refine le_trans (weightedDeg_X_mul_le j _) ?_
          have hlast : k - 2 - j.val = 1 := by omega
          rw [hlast]
          exact add_le_add_left (weightedDeg_mapCoeffDeriv_le B.dY p) _
    have hmul' : weightedDeg k (MvPolynomial.C B.invDelta * body) ≤
        weightedDeg k p + ((1 : ℕ) : WithBot ℕ) := by
      calc
        weightedDeg k (MvPolynomial.C B.invDelta * body)
            ≤ weightedDeg k (MvPolynomial.C B.invDelta) + weightedDeg k body := weightedDeg_mul_le _ _
        _ ≤ ((0 : ℕ) : WithBot ℕ) + (weightedDeg k p + ((1 : ℕ) : WithBot ℕ)) :=
              add_le_add (weightedDeg_C_le _) hbody
        _ = weightedDeg k p + ((1 : ℕ) : WithBot ℕ) := by
              cases weightedDeg k p <;> simp
    have hnat : 1 + (k - 1) = k := by omega
    calc
      weightedDeg k (MvPolynomial.C B.invDelta * body) + ((k - 1 : ℕ) : WithBot ℕ)
          ≤ (weightedDeg k p + ((1 : ℕ) : WithBot ℕ)) + ((k - 1 : ℕ) : WithBot ℕ) :=
            add_le_add_left hmul' _
      _ = weightedDeg k p + ((k : ℕ) : WithBot ℕ) := by
            rw [add_assoc, wb_add, hnat]

private theorem vsiGamma_support {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) (h : vsiGamma k B a b c ≠ 0) :
    weightedDeg k (vsiGamma k B a b c) ≤ ((0 : ℕ) : WithBot ℕ) ∧
      (a.val + 1) + (b.val + 1) = (c.val + 1) + (k - 1) := by
  unfold vsiGamma at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4 h5 h6
  · exact ⟨weightedDeg_C_le _, by omega⟩
  · exact absurd rfl h
  · exact ⟨weightedDeg_C_le _, by omega⟩
  · exact absurd rfl h
  · exact ⟨weightedDeg_C_le _, by omega⟩
  · exact absurd rfl h
  · exact absurd rfl h

private theorem cStruct_support {k : ℕ} (_hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) (h : cStruct k B a b c ≠ 0) :
    weightedDeg k (cStruct k B a b c) ≤ ((0 : ℕ) : WithBot ℕ) ∧
      (a.val + 1) + (b.val + 1) = (c.val + 1) + (k - 1) := by
  unfold cStruct at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨weightedDeg_C_le _, by omega⟩
  · exact ⟨weightedDeg_C_le _, by omega⟩
  · exact absurd rfl h

private theorem vsiGammaLow_support {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a b c : Fin k) (h : vsiGammaLow k B a b c ≠ 0) :
    weightedDeg k (vsiGammaLow k B a b c) ≤ ((0 : ℕ) : WithBot ℕ) ∧
      (a.val + 1) + (b.val + 1) + (c.val + 1) = 2 * k := by
  rw [vsiGammaLow_eval] at h ⊢
  obtain ⟨hdeg, hidx⟩ := vsiGamma_support hk B a b ⟨k - 1 - c.val, by omega⟩ h
  exact ⟨hdeg, by simp at hidx; omega⟩

private theorem weightedDeg_vsiRiemannLow {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R]
    [Algebra ℝ R] (B : DiffBase k R) (a b c d : Fin k) :
    weightedDeg k (vsiRiemannLow k B a b c d) + ((3 * k - 1 : ℕ) : WithBot ℕ) ≤
      (((a.val + 1) + (b.val + 1) + (c.val + 1) + (d.val + 1) : ℕ) : WithBot ℕ) := by
  let N : ℕ := (a.val + 1) + (b.val + 1) + (c.val + 1) + (d.val + 1)
  have hterm : ∀ x : VSIRing k R,
      (x ≠ 0 → weightedDeg k x + ((3 * k - 1 : ℕ) : WithBot ℕ) ≤ (N : WithBot ℕ)) →
      weightedDeg k x + ((3 * k - 1 : ℕ) : WithBot ℕ) ≤ (N : WithBot ℕ) := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, weightedDeg_zero]; simp
    · exact hx h0
  unfold vsiRiemannLow
  refine weightedDeg_add_shift_le _ _ _ N
    (weightedDeg_sub_shift_le _ _ _ N ?_ ?_)
    (weightedDeg_sum_shift_le _ _ _ N fun e _ => ?_)
  · refine hterm _ fun hne => ?_
    have hgne : vsiGammaLow k B b c d ≠ 0 := by
      intro h0; rw [h0, eFrame_zero] at hne; exact hne rfl
    obtain ⟨hdeg, hidx⟩ := vsiGammaLow_support hk B b c d hgne
    have he := weightedDeg_eFrame_le hk B a (vsiGammaLow k B b c d)
    have hnat1 : (k - 1) + 2 * k = 3 * k - 1 := by omega
    have hnat2 : 0 + (a.val + 1) + 2 * k = N := by omega
    calc
      weightedDeg k (eFrame k B a (vsiGammaLow k B b c d)) + ((3 * k - 1 : ℕ) : WithBot ℕ)
          = (weightedDeg k (eFrame k B a (vsiGammaLow k B b c d)) + ((k - 1 : ℕ) : WithBot ℕ)) +
              ((2 * k : ℕ) : WithBot ℕ) := by rw [add_assoc, wb_add, hnat1]
      _ ≤ (weightedDeg k (vsiGammaLow k B b c d) + ((a.val + 1 : ℕ) : WithBot ℕ)) +
            ((2 * k : ℕ) : WithBot ℕ) := add_le_add_left he _
      _ ≤ (((0 : ℕ) : WithBot ℕ) + ((a.val + 1 : ℕ) : WithBot ℕ)) + ((2 * k : ℕ) : WithBot ℕ) :=
            add_le_add_left (add_le_add_left hdeg _) _
      _ = (N : WithBot ℕ) := by rw [wb_add, wb_add, hnat2]
  · refine hterm _ fun hne => ?_
    have hgne : vsiGammaLow k B a c d ≠ 0 := by
      intro h0; rw [h0, eFrame_zero] at hne; exact hne rfl
    obtain ⟨hdeg, hidx⟩ := vsiGammaLow_support hk B a c d hgne
    have he := weightedDeg_eFrame_le hk B b (vsiGammaLow k B a c d)
    have hnat1 : (k - 1) + 2 * k = 3 * k - 1 := by omega
    have hnat2 : 0 + (b.val + 1) + 2 * k = N := by omega
    calc
      weightedDeg k (eFrame k B b (vsiGammaLow k B a c d)) + ((3 * k - 1 : ℕ) : WithBot ℕ)
          = (weightedDeg k (eFrame k B b (vsiGammaLow k B a c d)) + ((k - 1 : ℕ) : WithBot ℕ)) +
              ((2 * k : ℕ) : WithBot ℕ) := by rw [add_assoc, wb_add, hnat1]
      _ ≤ (weightedDeg k (vsiGammaLow k B a c d) + ((b.val + 1 : ℕ) : WithBot ℕ)) +
            ((2 * k : ℕ) : WithBot ℕ) := add_le_add_left he _
      _ ≤ (((0 : ℕ) : WithBot ℕ) + ((b.val + 1 : ℕ) : WithBot ℕ)) + ((2 * k : ℕ) : WithBot ℕ) :=
            add_le_add_left (add_le_add_left hdeg _) _
      _ = (N : WithBot ℕ) := by rw [wb_add, wb_add, hnat2]
  · refine weightedDeg_sub_shift_le _ _ _ N (weightedDeg_sub_shift_le _ _ _ N ?_ ?_) ?_
    · refine hterm _ fun hne => ?_
      obtain ⟨hd1, hi1⟩ := vsiGamma_support hk B b c e (left_ne_zero_of_mul hne)
      obtain ⟨hd2, hi2⟩ := vsiGammaLow_support hk B a e d (right_ne_zero_of_mul hne)
      have hdm : weightedDeg k (vsiGamma k B b c e * vsiGammaLow k B a e d) ≤ ((0 : ℕ) : WithBot ℕ) :=
        le_trans (weightedDeg_mul_le _ _) (add_le_add hd1 hd2)
      have hnat : 0 + (3 * k - 1) = N := by omega
      calc
        weightedDeg k _ + ((3 * k - 1 : ℕ) : WithBot ℕ)
            ≤ ((0 : ℕ) : WithBot ℕ) + ((3 * k - 1 : ℕ) : WithBot ℕ) := add_le_add_left hdm _
        _ = (N : WithBot ℕ) := by rw [wb_add, hnat]
    · refine hterm _ fun hne => ?_
      obtain ⟨hd1, hi1⟩ := vsiGamma_support hk B a c e (left_ne_zero_of_mul hne)
      obtain ⟨hd2, hi2⟩ := vsiGammaLow_support hk B b e d (right_ne_zero_of_mul hne)
      have hdm : weightedDeg k (vsiGamma k B a c e * vsiGammaLow k B b e d) ≤ ((0 : ℕ) : WithBot ℕ) :=
        le_trans (weightedDeg_mul_le _ _) (add_le_add hd1 hd2)
      have hnat : 0 + (3 * k - 1) = N := by omega
      calc
        weightedDeg k _ + ((3 * k - 1 : ℕ) : WithBot ℕ)
            ≤ ((0 : ℕ) : WithBot ℕ) + ((3 * k - 1 : ℕ) : WithBot ℕ) := add_le_add_left hdm _
        _ = (N : WithBot ℕ) := by rw [wb_add, hnat]
    · refine hterm _ fun hne => ?_
      obtain ⟨hd1, hi1⟩ := cStruct_support hk B a b e (left_ne_zero_of_mul hne)
      obtain ⟨hd2, hi2⟩ := vsiGammaLow_support hk B e c d (right_ne_zero_of_mul hne)
      have hdm : weightedDeg k (cStruct k B a b e * vsiGammaLow k B e c d) ≤ ((0 : ℕ) : WithBot ℕ) :=
        le_trans (weightedDeg_mul_le _ _) (add_le_add hd1 hd2)
      have hnat : 0 + (3 * k - 1) = N := by omega
      calc
        weightedDeg k _ + ((3 * k - 1 : ℕ) : WithBot ℕ)
            ≤ ((0 : ℕ) : WithBot ℕ) + ((3 * k - 1 : ℕ) : WithBot ℕ) := add_le_add_left hdm _
        _ = (N : WithBot ℕ) := by rw [wb_add, hnat]

private theorem weightedDeg_covDerivR {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) :
    ∀ (m : ℕ) (idx : Fin (m + 4) → Fin k),
      weightedDeg k (covDerivR k B m idx) + (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ) ≤
        ((∑ r : Fin (m + 4), ((idx r).val + 1) : ℕ) : WithBot ℕ) := by
  intro m
  induction m with
  | zero =>
      intro idx
      have hsum4 : ∑ r : Fin (0 + 4), ((idx r).val + 1) =
          ((idx 0).val + 1) + ((idx 1).val + 1) + ((idx 2).val + 1) + ((idx 3).val + 1) := by
        simpa [add_assoc] using Fin.sum_univ_four (fun r : Fin 4 => (idx r).val + 1)
      simp only [covDerivR, zero_mul, add_zero]
      rw [hsum4]
      exact weightedDeg_vsiRiemannLow hk B (idx 0) (idx 1) (idx 2) (idx 3)
  | succ m ih =>
      intro idx
      simp only [covDerivR]
      refine weightedDeg_sub_shift_le _ _ _ _ ?_
        (weightedDeg_sum_shift_le _ _ _ _ fun r _ => weightedDeg_sum_shift_le _ _ _ _ fun e _ => ?_)
      · have h1 := weightedDeg_eFrame_le hk B (idx 0) (covDerivR k B m (fun r => idx r.succ))
        have h2 := ih (fun r => idx r.succ)
        have hnat1 : (((3 * k - 1) + (m + 1) * (k - 1) : ℕ) : WithBot ℕ) =
            ((k - 1 : ℕ) : WithBot ℕ) + (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ) := by
          rw [wb_add]; congr 1; ring
        have hsum_eq : ∑ j : Fin (m + 1 + 4), ((idx j).val + 1) =
            ((idx 0).val + 1) + ∑ r : Fin (m + 4), ((idx r.succ).val + 1) :=
          Fin.sum_univ_succ (fun j : Fin (m + 1 + 4) => (idx j).val + 1)
        calc
          weightedDeg k (eFrame k B (idx 0) (covDerivR k B m (fun r => idx r.succ))) +
              (((3 * k - 1) + (m + 1) * (k - 1) : ℕ) : WithBot ℕ)
              = (weightedDeg k (eFrame k B (idx 0) (covDerivR k B m (fun r => idx r.succ))) +
                  ((k - 1 : ℕ) : WithBot ℕ)) +
                  (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ) := by
                    rw [hnat1]; exact (add_assoc _ _ _).symm
          _ ≤ (weightedDeg k (covDerivR k B m (fun r => idx r.succ)) +
                (((idx 0).val + 1 : ℕ) : WithBot ℕ)) +
                (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ) := add_le_add_left h1 _
          _ = (weightedDeg k (covDerivR k B m (fun r => idx r.succ)) +
                (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ)) +
                (((idx 0).val + 1 : ℕ) : WithBot ℕ) := by ac_rfl
          _ ≤ ((∑ r : Fin (m + 4), ((idx r.succ).val + 1) : ℕ) : WithBot ℕ) +
                (((idx 0).val + 1 : ℕ) : WithBot ℕ) := add_le_add_left h2 _
          _ = ((∑ j : Fin (m + 1 + 4), ((idx j).val + 1) : ℕ) : WithBot ℕ) := by
                rw [wb_add, Nat.add_comm, ← hsum_eq]
      · by_cases hne : vsiGamma k B (idx 0) (idx r.succ) e *
            covDerivR k B m (Function.update (fun j => idx j.succ) r e) = 0
        · rw [hne, weightedDeg_zero]; simp
        · obtain ⟨hdegG, hidxG⟩ := vsiGamma_support hk B (idx 0) (idx r.succ) e (left_ne_zero_of_mul hne)
          have hih := ih (Function.update (fun j => idx j.succ) r e)
          have hmul_le :
              weightedDeg k (vsiGamma k B (idx 0) (idx r.succ) e *
                covDerivR k B m (Function.update (fun j => idx j.succ) r e)) ≤
              weightedDeg k (covDerivR k B m (Function.update (fun j => idx j.succ) r e)) := by
            calc
              weightedDeg k _ ≤ weightedDeg k (vsiGamma k B (idx 0) (idx r.succ) e) +
                  weightedDeg k (covDerivR k B m (Function.update (fun j => idx j.succ) r e)) :=
                weightedDeg_mul_le _ _
              _ ≤ ((0 : ℕ) : WithBot ℕ) +
                  weightedDeg k (covDerivR k B m (Function.update (fun j => idx j.succ) r e)) :=
                add_le_add_left hdegG _
              _ = weightedDeg k (covDerivR k B m (Function.update (fun j => idx j.succ) r e)) := by
                cases weightedDeg k (covDerivR k B m (Function.update (fun j => idx j.succ) r e)) <;> simp
          have hsum_upd :
              (∑ j : Fin (m + 4), ((Function.update (fun j => idx j.succ) r e j).val + 1)) + (k - 1) =
                ∑ j : Fin (m + 1 + 4), ((idx j).val + 1) := by
            have hR : ∑ j : Fin (m + 1 + 4), ((idx j).val + 1) =
                ((idx 0).val + 1) + ∑ j : Fin (m + 4), ((idx j.succ).val + 1) :=
              Fin.sum_univ_succ (fun j : Fin (m + 1 + 4) => (idx j).val + 1)
            have hsplit1 := (Finset.add_sum_erase _ (fun j : Fin (m + 4) =>
              ((Function.update (fun i => idx i.succ) r e j).val + 1)) (Finset.mem_univ r)).symm
            have hsplit2 := (Finset.add_sum_erase _ (fun j : Fin (m + 4) =>
              ((idx j.succ).val + 1)) (Finset.mem_univ r)).symm
            have herase :
                ∑ j ∈ Finset.univ.erase r, ((Function.update (fun i => idx i.succ) r e j).val + 1) =
                ∑ j ∈ Finset.univ.erase r, ((idx j.succ).val + 1) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have hself : Function.update (fun i => idx i.succ) r e r = e :=
              Function.update_self r e (fun i => idx i.succ)
            rw [hR, hsplit1, hself, herase, hsplit2]
            omega
          have hnat1 : (((3 * k - 1) + (m + 1) * (k - 1) : ℕ) : WithBot ℕ) =
              (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ) + ((k - 1 : ℕ) : WithBot ℕ) := by
            rw [wb_add]; congr 1; ring
          calc
            weightedDeg k _ + (((3 * k - 1) + (m + 1) * (k - 1) : ℕ) : WithBot ℕ)
                = (weightedDeg k _ + (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ)) +
                    ((k - 1 : ℕ) : WithBot ℕ) := by
                      rw [hnat1]; exact (add_assoc _ _ _).symm
            _ ≤ (weightedDeg k (covDerivR k B m (Function.update (fun j => idx j.succ) r e)) +
                  (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ)) + ((k - 1 : ℕ) : WithBot ℕ) :=
                  add_le_add_left (add_le_add_left hmul_le _) _
            _ ≤ ((∑ j : Fin (m + 4), ((Function.update (fun j => idx j.succ) r e j).val + 1) : ℕ) : WithBot ℕ) +
                  ((k - 1 : ℕ) : WithBot ℕ) := add_le_add_left hih _
            _ = ((∑ j : Fin (m + 1 + 4), ((idx j).val + 1) : ℕ) : WithBot ℕ) := by
                  rw [wb_add, hsum_upd]

private theorem covDerivR_index_sum_ge {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (m : ℕ) (idx : Fin (m + 4) → Fin k) (hne : covDerivR k B m idx ≠ 0) :
    (3 * k - 1) + m * (k - 1) ≤ ∑ r : Fin (m + 4), ((idx r).val + 1) := by
  have h := weightedDeg_covDerivR hk B m idx
  have hne_bot : weightedDeg k (covDerivR k B m idx) ≠ ⊥ := by
    obtain ⟨mon, hmon⟩ := MvPolynomial.support_nonempty.mpr hne
    have hle : (monoWeight k mon : WithBot ℕ) ≤ weightedDeg k (covDerivR k B m idx) :=
      Finset.le_sup (f := fun m => (monoWeight k m : WithBot ℕ)) hmon
    intro hbot; rw [hbot] at hle; exact absurd hle (by simp)
  cases hd : weightedDeg k (covDerivR k B m idx) with
  | bot => exact absurd hd hne_bot
  | coe v =>
      rw [hd] at h
      have hnat : v + ((3 * k - 1) + m * (k - 1)) ≤ ∑ r : Fin (m + 4), ((idx r).val + 1) :=
        WithBot.coe_le_coe.mp h
      omega

private theorem nilpLow_support {k : ℕ} (a b : Fin k) (h : nilpLow k a b ≠ 0) :
    (a.val + 1) + (b.val + 1) = k + 2 := by
  unfold nilpLow at h
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : nilpMat k a c ≠ 0 := left_ne_zero_of_mul hc
  have h2 : h1Mat k c b ≠ 0 := right_ne_zero_of_mul hc
  unfold nilpMat at h1
  unfold h1Mat at h2
  split_ifs at h1 with ha
  · split_ifs at h2 with hb
    · omega
    · exact absurd rfl h2
  · exact absurd rfl h1

private theorem h1Mat_support {k : ℕ} (a b : Fin k) (h : h1Mat k a b ≠ 0) :
    (a.val + 1) + (b.val + 1) = k + 1 := by
  unfold h1Mat at h
  split_ifs at h with hab
  · omega
  · exact absurd rfl h

private theorem evalFactor_index_sum {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) :
    ∀ (f : VSIFactor) (idx : Fin f.arity → Fin k),
      evalFactor k B f idx ≠ 0 →
      f.arity * (k + 1) ≤ 2 * ∑ a : Fin f.arity, ((idx a).val + 1) ∧
      (f ≠ .metric → f.arity * (k + 1) < 2 * ∑ a : Fin f.arity, ((idx a).val + 1))
  | .metric, idx, hne => by
      let idx' : Fin 2 → Fin k := idx
      have hmat : h1Mat k (idx' 0) (idx' 1) ≠ 0 := by
        intro h0; apply hne; simp [evalFactor, idx', h0]
      have hs := h1Mat_support _ _ hmat
      have hsum : ∑ a : Fin 2, ((idx' a).val + 1) = ((idx' 0).val + 1) + ((idx' 1).val + 1) :=
        Fin.sum_univ_two _
      change 2 * (k + 1) ≤ 2 * ∑ a : Fin 2, ((idx' a).val + 1) ∧
        (VSIFactor.metric ≠ .metric → 2 * (k + 1) < 2 * ∑ a : Fin 2, ((idx' a).val + 1))
      rw [hsum]
      exact ⟨by omega, fun h => absurd rfl h⟩
  | .nilpotent, idx, hne => by
      let idx' : Fin 2 → Fin k := idx
      have hmat : nilpLow k (idx' 0) (idx' 1) ≠ 0 := by
        intro h0; apply hne; simp [evalFactor, idx', h0]
      have hs := nilpLow_support _ _ hmat
      have hsum : ∑ a : Fin 2, ((idx' a).val + 1) = ((idx' 0).val + 1) + ((idx' 1).val + 1) :=
        Fin.sum_univ_two _
      change 2 * (k + 1) ≤ 2 * ∑ a : Fin 2, ((idx' a).val + 1) ∧
        (VSIFactor.nilpotent ≠ .metric → 2 * (k + 1) < 2 * ∑ a : Fin 2, ((idx' a).val + 1))
      rw [hsum]
      exact ⟨by omega, fun _ => by omega⟩
  | .covR m, idx, hne => by
      have hs := covDerivR_index_sum_ge hk B m idx hne
      have h1 : 2 * ((3 * k - 1) + m * (k - 1)) = (m + 4) * (k + 1) + (2 * k - 6) + m * (k - 3) := by
        zify [show 1 ≤ 3 * k by omega, show 1 ≤ k by omega, show 6 ≤ 2 * k by omega,
          show 3 ≤ k by omega]
        ring
      have hpos : 0 < (2 * k - 6) + m * (k - 3) := by omega
      change (m + 4) * (k + 1) ≤ 2 * ∑ r : Fin (m + 4), ((idx r).val + 1) ∧
        (VSIFactor.covR m ≠ .metric →
          (m + 4) * (k + 1) < 2 * ∑ r : Fin (m + 4), ((idx r).val + 1))
      exact ⟨by omega, fun _ => by omega⟩

private theorem completeContraction_eq_zero {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R]
    [Algebra ℝ R] (B : DiffBase k R) {s p : ℕ} (L : Fin s → VSIFactor)
    (P : CompletePairing L p) (hnonmetric : ∃ j : Fin s, L j ≠ .metric) :
    completeContraction k B L P = 0 := by
  unfold completeContraction
  refine Finset.sum_eq_zero fun assign _ => ?_
  by_contra hne
  have hfac_ne : ∀ j : Fin s, evalFactor k B (L j) (fun a => assign ⟨j, a⟩) ≠ 0 := by
    intro j hj
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
  have hpair_ne : ∀ r : Fin p,
      h1Mat k (assign (P.equiv (Sum.inl r))) (assign (P.equiv (Sum.inr r))) ≠ 0 := by
    intro r hr
    apply hne
    have h0 : MvPolynomial.C
        ((h1Mat k (assign (P.equiv (Sum.inl r))) (assign (P.equiv (Sum.inr r)))) • (1 : R)) =
        (0 : VSIRing k R) := by
      rw [hr, zero_smul, map_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
  have hpair_sum : ∑ slot : ContractionSlot L, ((assign slot).val + 1) = p * (k + 1) := by
    rw [← Equiv.sum_comp P.equiv (fun slot => (assign slot).val + 1), Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    have hconst : ∀ r : Fin p,
        ((assign (P.equiv (Sum.inl r))).val + 1) + ((assign (P.equiv (Sum.inr r))).val + 1) = k + 1 :=
      fun r => h1Mat_support _ _ (hpair_ne r)
    simp [hconst]
  have hcard : ∑ j : Fin s, (L j).arity = 2 * p := by
    have h1 := Fintype.card_congr P.equiv
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at h1
    omega
  obtain ⟨j₀, hj₀⟩ := hnonmetric
  have hsum_strict :
      (∑ j : Fin s, (L j).arity * (k + 1)) <
        ∑ j : Fin s, (2 * ∑ a : Fin (L j).arity, ((assign ⟨j, a⟩).val + 1)) :=
    Finset.sum_lt_sum
      (fun j _ => (evalFactor_index_sum hk B (L j) (fun a => assign ⟨j, a⟩) (hfac_ne j)).1)
      ⟨j₀, Finset.mem_univ j₀,
        (evalFactor_index_sum hk B (L j₀) (fun a => assign ⟨j₀, a⟩) (hfac_ne j₀)).2 hj₀⟩
  rw [← Finset.sum_mul, hcard, ← Finset.mul_sum] at hsum_strict
  have hsigma :
      ∑ j : Fin s, ∑ a : Fin (L j).arity, ((assign ⟨j, a⟩).val + 1) =
        ∑ slot : ContractionSlot L, ((assign slot).val + 1) :=
    (Fintype.sum_sigma (fun slot : ContractionSlot L => (assign slot).val + 1)).symm
  rw [hsigma, hpair_sum, mul_assoc] at hsum_strict
  exact lt_irrefl _ hsum_strict

/-! ### Part 4: Curvature operator trace vanishing and strict nilpotency -/

private theorem curvOpMatrix_entry_drop {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (cd ab : BivectorIdx k) (hne : curvOpMatrix k B cd ab ≠ 0) :
    cd.1.1.val + cd.1.2.val + (k - 3) ≤ ab.1.1.val + ab.1.2.val := by
  unfold curvOpMatrix at hne
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hR : vsiRiemannLow k B ab.1.1 ab.1.2 p q ≠ 0 := right_ne_zero_of_mul hq
  have hH : h1Mat k cd.1.1 p * h1Mat k cd.1.2 q ≠ 0 := by
    intro h0
    apply left_ne_zero_of_mul hq
    rw [h0, zero_smul, map_zero]
  have hp1 := h1Mat_support _ _ (left_ne_zero_of_mul hH)
  have hq1 := h1Mat_support _ _ (right_ne_zero_of_mul hH)
  have hidx := covDerivR_index_sum_ge hk B 0 ![ab.1.1, ab.1.2, p, q] (by simpa [covDerivR] using hR)
  have hsum4 :
      ∑ r : Fin (0 + 4), ((![ab.1.1, ab.1.2, p, q] r).val + 1) =
        (ab.1.1.val + 1) + (ab.1.2.val + 1) + (p.val + 1) + (q.val + 1) := by
    simpa [add_assoc] using Fin.sum_univ_four (fun r : Fin 4 => ((![ab.1.1, ab.1.2, p, q] r).val + 1))
  rw [hsum4] at hidx
  simp only [zero_mul, add_zero] at hidx
  omega

private theorem curvOpMatrix_pow_drop {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) :
    ∀ (r : ℕ) (cd ab : BivectorIdx k),
      ((curvOpMatrix k B) ^ r) cd ab ≠ 0 →
        cd.1.1.val + cd.1.2.val + r * (k - 3) ≤ ab.1.1.val + ab.1.2.val := by
  intro r
  induction r with
  | zero =>
      intro cd ab hne
      simp only [pow_zero, Matrix.one_apply] at hne
      split_ifs at hne with h
      · subst h; simp
      · exact absurd rfl hne
  | succ r ih =>
      intro cd ab hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨ef, _, hef⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := ih cd ef (left_ne_zero_of_mul hef)
      have h2 := curvOpMatrix_entry_drop hk B ef ab (right_ne_zero_of_mul hef)
      have hmul : (r + 1) * (k - 3) = r * (k - 3) + (k - 3) := by ring
      omega

private theorem curvOpMatrix_trace_zero {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (r : ℕ) (hr : 1 ≤ r) :
    Matrix.trace ((curvOpMatrix k B) ^ r) = 0 := by
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_eq_zero fun ab _ => ?_
  by_contra hne
  have h := curvOpMatrix_pow_drop hk B r ab ab hne
  have hk3 : 1 ≤ k - 3 := by omega
  have hpos : 1 ≤ r * (k - 3) := by nlinarith
  omega

private theorem curvOpMatrix_nilpotent {k : ℕ} (hk : 4 ≤ k) {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) :
    (curvOpMatrix k B) ^ (2 * k) = 0 := by
  refine Matrix.ext fun cd ab => ?_
  by_contra hne
  have h := curvOpMatrix_pow_drop hk B (2 * k) cd ab hne
  have h1 := ab.1.1.isLt
  have h2 := ab.1.2.isLt
  have hk3 : 1 ≤ k - 3 := by omega
  have h3 : 2 * k ≤ (2 * k) * (k - 3) := by nlinarith
  omega

/-! ### Part 5: Concrete `C^∞` realization of `DiffBase k` on `vsiOmega k F` -/

private theorem vsiOmega_isOpen (k : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    IsOpen (vsiOmega k F) := by
  have hcont : Continuous (fun p : ℝ × ℝ => F p.1 + ((k - 1 : ℕ) : ℝ) * p.2) :=
    (hF.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd)
  exact isOpen_ne.preimage hcont

private noncomputable def extZero (k : ℕ) (F : ℝ → ℝ) (f : vsiOmega k F → ℝ) (p : ℝ × ℝ) : ℝ :=
  open Classical in if h : p ∈ vsiOmega k F then f ⟨p, h⟩ else 0

private noncomputable def smoothSubalgebra (k : ℕ) (F : ℝ → ℝ) :
    Subalgebra ℝ (vsiOmega k F → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ (extZero k F f) (vsiOmega k F)}
  mul_mem' {a b} ha hb := by
    refine (ha.mul hb).congr fun p hp => ?_
    simp [extZero, hp]
  add_mem' {a b} ha hb := by
    refine (ha.add hb).congr fun p hp => ?_
    simp [extZero, hp]
  algebraMap_mem' c := by
    refine (contDiffOn_const (c := c)).congr fun p hp => ?_
    simp [extZero, hp]

private theorem proposition_6_1_smooth_base_proof : proposition_6_1_smooth_base_stmt := by
  classical
  intro k hk F hF
  have hopen := vsiOmega_isOpen k hF
  let S := smoothSubalgebra k F
  have hdirSmooth : ∀ (v : ℝ × ℝ) (a : S),
      ContDiffOn ℝ ∞ (extZero k F fun q => fderiv ℝ (extZero k F a.1) q.1 v) (vsiOmega k F) := by
    intro v a
    have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (extZero k F a.1)) (vsiOmega k F) :=
      a.2.fderiv_of_isOpen hopen le_rfl
    exact (hfderiv.clm_apply (contDiffOn_const (c := v))).congr fun p hp => by simp [extZero, hp]
  let dirOp : (ℝ × ℝ) → (S →ₗ[ℝ] S) := fun v =>
    { toFun := fun a => ⟨fun q => fderiv ℝ (extZero k F a.1) q.1 v, hdirSmooth v a⟩
      map_add' := fun a b => Subtype.ext <| funext fun q => by
        have ha : DifferentiableAt ℝ (extZero k F a.1) q.1 :=
          (a.2.contDiffAt (hopen.mem_nhds q.2)).differentiableAt (by simp)
        have hb : DifferentiableAt ℝ (extZero k F b.1) q.1 :=
          (b.2.contDiffAt (hopen.mem_nhds q.2)).differentiableAt (by simp)
        have hev : extZero k F (a + b).1 =ᶠ[nhds q.1]
            (extZero k F a.1 + extZero k F b.1) := by
          filter_upwards [hopen.mem_nhds q.2] with p hp
          simp [extZero, hp]
        change fderiv ℝ (extZero k F (a + b).1) q.1 v =
          fderiv ℝ (extZero k F a.1) q.1 v + fderiv ℝ (extZero k F b.1) q.1 v
        rw [hev.fderiv_eq, fderiv_add ha hb]
        rfl
      map_smul' := fun c a => Subtype.ext <| funext fun q => by
        have ha : DifferentiableAt ℝ (extZero k F a.1) q.1 :=
          (a.2.contDiffAt (hopen.mem_nhds q.2)).differentiableAt (by simp)
        have hev : extZero k F (c • a).1 =ᶠ[nhds q.1]
            fun p => c * extZero k F a.1 p := by
          filter_upwards [hopen.mem_nhds q.2] with p hp
          simp [extZero, hp]
        change fderiv ℝ (extZero k F (c • a).1) q.1 v = c * fderiv ℝ (extZero k F a.1) q.1 v
        rw [hev.fderiv_eq, fderiv_const_mul ha c]
        rfl }
  have hleibniz : ∀ v (a b : S), dirOp v (a * b) = dirOp v a * b + a * dirOp v b := by
    intro v a b
    refine Subtype.ext <| funext fun q => ?_
    have ha : DifferentiableAt ℝ (extZero k F a.1) q.1 :=
      (a.2.contDiffAt (hopen.mem_nhds q.2)).differentiableAt (by simp)
    have hb : DifferentiableAt ℝ (extZero k F b.1) q.1 :=
      (b.2.contDiffAt (hopen.mem_nhds q.2)).differentiableAt (by simp)
    have hev : extZero k F (a * b).1 =ᶠ[nhds q.1]
        (extZero k F a.1 * extZero k F b.1) := by
      filter_upwards [hopen.mem_nhds q.2] with p hp
      simp [extZero, hp]
    change fderiv ℝ (extZero k F (a * b).1) q.1 v =
      fderiv ℝ (extZero k F a.1) q.1 v * b.1 q + a.1 q * fderiv ℝ (extZero k F b.1) q.1 v
    rw [hev.fderiv_eq, fderiv_mul ha hb]
    simp only [add_apply, smul_apply, smul_eq_mul,
      extZero, q.2, ↓reduceDIte]
    ring
  have hcomm : ∀ a : S, dirOp (1, 0) (dirOp (0, 1) a) = dirOp (0, 1) (dirOp (1, 0) a) := by
    intro a
    refine Subtype.ext <| funext fun q => ?_
    have hca : ContDiffAt ℝ ∞ (extZero k F a.1) q.1 := a.2.contDiffAt (hopen.mem_nhds q.2)
    have hca2 : ContDiffAt ℝ 2 (extZero k F a.1) q.1 := hca.of_le (by simp)
    have hsymm := hca2.isSymmSndFDerivAt (by simp)
    have hev1 : extZero k F (dirOp (0, 1) a).1 =ᶠ[nhds q.1]
        fun p => fderiv ℝ (extZero k F a.1) p (0, 1) := by
      filter_upwards [hopen.mem_nhds q.2] with p hp
      simp [extZero, dirOp, hp]
    have hev2 : extZero k F (dirOp (1, 0) a).1 =ᶠ[nhds q.1]
        fun p => fderiv ℝ (extZero k F a.1) p (1, 0) := by
      filter_upwards [hopen.mem_nhds q.2] with p hp
      simp [extZero, dirOp, hp]
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (extZero k F a.1)) q.1 :=
      (hca.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hclm1 : fderiv ℝ (fun p => fderiv ℝ (extZero k F a.1) p (0, 1)) q.1 (1, 0) =
        fderiv ℝ (fderiv ℝ (extZero k F a.1)) q.1 (1, 0) (0, 1) := by
      have h := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q.1
        hdiff_fd.hasFDerivAt
      exact congrFun (congrArg DFunLike.coe h.fderiv) (1, 0)
    have hclm2 : fderiv ℝ (fun p => fderiv ℝ (extZero k F a.1) p (1, 0)) q.1 (0, 1) =
        fderiv ℝ (fderiv ℝ (extZero k F a.1)) q.1 (0, 1) (1, 0) := by
      have h := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q.1
        hdiff_fd.hasFDerivAt
      exact congrFun (congrArg DFunLike.coe h.fderiv) (0, 1)
    change fderiv ℝ (extZero k F (dirOp (0, 1) a).1) q.1 (1, 0) =
      fderiv ℝ (extZero k F (dirOp (1, 0) a).1) q.1 (0, 1)
    rw [hev1.fderiv_eq, hev2.fderiv_eq, hclm1, hclm2]
    exact hsymm.eq (1, 0) (0, 1)
  have hdelta_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 + ((k - 1 : ℕ) : ℝ) * p.2) (vsiOmega k F) :=
    ((hF.comp contDiff_fst).add (contDiff_const.mul contDiff_snd)).contDiffOn
  let deltaEl : S :=
    ⟨fun q => F q.1.1 + ((k - 1 : ℕ) : ℝ) * q.1.2,
      hdelta_smooth.congr fun p hp => by simp [extZero, hp]⟩
  let invDeltaEl : S :=
    ⟨fun q => (F q.1.1 + ((k - 1 : ℕ) : ℝ) * q.1.2)⁻¹,
      (hdelta_smooth.inv fun p hp => hp).congr fun p hp => by simp [extZero, hp]⟩
  let B : DiffBase k S :=
    { dRho := dirOp (1, 0)
      dY := dirOp (0, 1)
      dRho_mul := hleibniz (1, 0)
      dY_mul := hleibniz (0, 1)
      comm := hcomm
      delta := deltaEl
      invDelta := invDeltaEl
      delta_mul_inv := Subtype.ext <| funext fun q => mul_inv_cancel₀ q.2
      dY_delta := Subtype.ext <| funext fun q => by
        have hev : extZero k F deltaEl.1 =ᶠ[nhds q.1]
            ((fun p : ℝ × ℝ => F p.1) + (fun p : ℝ × ℝ => ((k - 1 : ℕ) : ℝ) * p.2)) := by
          filter_upwards [hopen.mem_nhds q.2] with p hp
          simp [extZero, deltaEl, hp]
        have h1 : HasFDerivAt (fun p : ℝ × ℝ => F p.1)
            ((fderiv ℝ F q.1.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) q.1 :=
          (hF.differentiable (by simp) q.1.1).hasFDerivAt.comp q.1 hasFDerivAt_fst
        have h2 : HasFDerivAt (fun p : ℝ × ℝ => ((k - 1 : ℕ) : ℝ) * p.2)
            (((k - 1 : ℕ) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q.1 :=
          hasFDerivAt_snd.const_smul ((k - 1 : ℕ) : ℝ)
        have hfd := (h1.add h2).fderiv
        change fderiv ℝ (extZero k F deltaEl.1) q.1 (0, 1) = ((k - 1 : ℕ) : ℝ) * 1
        rw [hev.fderiv_eq, hfd]
        simp }
  refine ⟨S, inferInstance, inferInstance, B, fun φ p => extZero k F φ.1 p,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [B, deltaEl, extZero, hp]
  · intro p hp; simp [B, invDeltaEl, extZero, hp]
  · intro φ ψ p hp; simp [extZero, hp]
  · intro φ ψ p hp; simp [extZero, hp]
  · intro c p hp; simp [extZero, hp]
  · intro φ p hp
    have hdiff : HasFDerivAt (extZero k F φ.1) (fderiv ℝ (extZero k F φ.1) p) p :=
      ((φ.2.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp := hdiff.comp_hasDerivAt p.1 hline
    have hval : extZero k F (B.dRho φ).1 p = fderiv ℝ (extZero k F φ.1) p (1, 0) := by
      simp [B, dirOp, extZero, hp]
    dsimp only
    rw [hval]
    exact hcomp
  · intro φ p hp
    have hdiff : HasFDerivAt (extZero k F φ.1) (fderiv ℝ (extZero k F φ.1) p) p :=
      ((φ.2.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hcomp := hdiff.comp_hasDerivAt p.2 hline
    have hval : extZero k F (B.dY φ).1 p = fderiv ℝ (extZero k F φ.1) p (0, 1) := by
      simp [B, dirOp, extZero, hp]
    dsimp only
    rw [hval]
    exact hcomp

/-! ### Part 6: Exact `∇Λ` nilpotent blowup and vanishing of `c₁` -/

private theorem nilpOpMat_pow_apply {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] :
    ∀ (m : ℕ) (c a : Fin k),
      ((nilpOpMat k (R := R)) ^ m) c a = if a.val = c.val + m then 1 else 0 := by
  intro m
  induction m with
  | zero =>
      intro c a
      simp only [pow_zero, add_zero, Matrix.one_apply]
      by_cases h : c = a
      · subst h; simp
      · have hne : a.val ≠ c.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hne]
  | succ m ih =>
      intro c a
      rw [pow_succ, Matrix.mul_apply]
      by_cases ha : a.val = c.val + (m + 1)
      · simp only [ha, ↓reduceIte]
        let mid : Fin k := ⟨c.val + m, by omega⟩
        rw [Finset.sum_eq_single mid]
        · rw [ih c mid]
          have hmid1 : mid.val = c.val + m := rfl
          have hmid2 : a.val = mid.val + 1 := by simp [mid]; omega
          simp [hmid1, nilpOpMat, nilpMat, hmid2]
        · intro b _ hbne
          rw [ih c b]
          have hne : b.val ≠ c.val + m := fun hv => hbne (Fin.ext hv)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ mid) h
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ih c b]
        by_cases hb : b.val = c.val + m
        · have hne : a.val ≠ c.val + m + 1 := by omega
          simp [hb, nilpOpMat, nilpMat, hne]
        · simp [hb]

private theorem eFrame_C_invDelta {k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (B : DiffBase k R) (a : Fin k) :
    eFrame k B a (MvPolynomial.C B.invDelta) =
      -(MvPolynomial.C (B.invDelta * B.invDelta) * eFrame k B a (MvPolynomial.C B.delta)) := by
  have h1 : eFrame k B a (MvPolynomial.C B.delta * MvPolynomial.C B.invDelta) = 0 := by
    rw [← MvPolynomial.C_mul, B.delta_mul_inv, map_one, eFrame_one]
  rw [eFrame_mul] at h1
  have h2 := congrArg (fun x => MvPolynomial.C B.invDelta * x) h1
  simp only [mul_zero, mul_add] at h2
  have h3 : MvPolynomial.C B.invDelta * (MvPolynomial.C B.delta * eFrame k B a (MvPolynomial.C B.invDelta)) =
      eFrame k B a (MvPolynomial.C B.invDelta) := by
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_comm B.invDelta B.delta, B.delta_mul_inv,
      map_one, one_mul]
  rw [h3] at h2
  have h4 : MvPolynomial.C B.invDelta * (eFrame k B a (MvPolynomial.C B.delta) * MvPolynomial.C B.invDelta) =
      MvPolynomial.C (B.invDelta * B.invDelta) * eFrame k B a (MvPolynomial.C B.delta) := by
    rw [MvPolynomial.C_mul]; ring
  rw [h4] at h2
  exact eq_neg_of_add_eq_zero_right h2

private theorem proposition_6_1_nabla_lambda_proof : proposition_6_1_nabla_lambda_stmt := by
  intro k hk R _ _ B
  have hmat :
      nablaLambdaMat k B =
        (MvPolynomial.C (σ := Fin (k - 2)) (-(((k * (k - 2) : ℕ) : ℝ) / 4) • (B.invDelta * B.invDelta))) •
            ((nilpOpMat k (R := R)) ^ (k - 2))
          + (MvPolynomial.C (σ := Fin (k - 2)) (-((k : ℝ) / 2) • (B.invDelta * B.invDelta))
              * eLast k B (MvPolynomial.C B.delta)) •
            ((nilpOpMat k (R := R)) ^ (k - 1)) := by
    refine Matrix.ext fun c a => ?_
    simp only [nablaLambdaMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      nilpOpMat_pow_apply]
    have hsum :
        ∑ b : Fin k, vsiGamma k B a b c * vsiLambda k B b =
          vsiGamma k B a ⟨0, by omega⟩ c * MvPolynomial.C (((k : ℝ) / 2) • B.invDelta) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [vsiLambda]
      · intro b _ hbne
        have hb0 : b.val ≠ 0 := fun hv => hbne (Fin.ext hv)
        simp [vsiLambda, hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    by_cases hc0 : c.val = 0
    · simp only [vsiLambda, hc0, ↓reduceIte, zero_add]
      rw [C_smul_eq, eFrame_smul_C, eFrame_C_invDelta]
      by_cases ha1 : a.val < k - 2
      · have hne1 : a.val ≠ k - 2 := by omega
        have hne2 : a.val ≠ k - 1 := by omega
        have hG0 : vsiGamma k B a ⟨0, by omega⟩ c = 0 := by
          unfold vsiGamma
          have ha_lt : a.val < k - 1 := by omega
          have h0_lt : (0 : ℕ) < k - 1 := by omega
          have hneq : a.val + 0 + 2 ≠ k := by omega
          simp [ha_lt, h0_lt, hneq]
        rw [eFrame_C hk B a B.delta, hG0]
        simp [ha1, hne1, hne2]
      · by_cases ha2 : a.val = k - 2
        · have hne2 : a.val ≠ k - 1 := by omega
          have ha_lt : a.val < k - 1 := by omega
          have h0_lt : (0 : ℕ) < k - 1 := by omega
          have hG : vsiGamma k B a ⟨0, by omega⟩ c =
              MvPolynomial.C (((k : ℝ) / 2) • B.invDelta) := by
            unfold vsiGamma
            have hsumk : a.val + 0 + 2 = k := by omega
            simp [ha_lt, h0_lt, hsumk, hc0]
          rw [eFrame_C hk B a B.delta, hG]
          simp only [ha1, hne2, ↓reduceIte]
          simp only [ha2, ↓reduceIte, B.dY_delta, mul_one, mul_zero, add_zero]
          have hcast : ((k * (k - 2) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 2) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
          have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hcast, hcast1, smul_neg, ← MvPolynomial.C_mul, ← C_smul_eq, ← C_smul_eq,
            ← MvPolynomial.C_mul, ← map_neg, ← map_add]
          congr 1
          rw [mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_one, ← neg_smul, ← add_smul]
          congr 1
          ring
        · have haeq : a.val = k - 1 := by omega
          have hne1 : a.val ≠ k - 2 := by omega
          have hG0 : vsiGamma k B a ⟨0, by omega⟩ c = 0 := by
            unfold vsiGamma
            have h0_lt : (0 : ℕ) < k - 1 := by omega
            have hcne : c.val ≠ 0 + 1 := by omega
            simp [haeq, h0_lt, hcne]
          have ha_fin : a = ⟨k - 1, by omega⟩ := Fin.ext haeq
          have hne1' : k - 1 ≠ k - 2 := by omega
          rw [hG0, zero_mul, add_zero, ha_fin]
          simp only [hne1', ↓reduceIte, mul_zero, zero_add, mul_one, eLast,
            show 0 < k by omega, ↓reduceDIte]
          rw [smul_neg, ← smul_mul_assoc, C_smul_eq, neg_smul]
          simp only [smul_mul_assoc, neg_mul]
    · simp only [vsiLambda, hc0, ↓reduceIte, eFrame_zero, zero_add]
      have hne2 : a.val ≠ c.val + (k - 1) := by omega
      simp only [hne2, ↓reduceIte, mul_zero, add_zero]
      by_cases hc1 : c.val = 1 ∧ a.val = k - 1
      · have hmatch : a.val = c.val + (k - 2) := by omega
        have h0_lt : (0 : ℕ) < k - 1 := by omega
        have hG : vsiGamma k B a ⟨0, by omega⟩ c =
            MvPolynomial.C ((((2 * (0 + 1) : ℝ) - (k : ℝ)) / 2) • B.invDelta) := by
          unfold vsiGamma
          simp [hc1.2, h0_lt, hc1.1]
        rw [hG, hmatch]
        simp only [↓reduceIte, mul_one, ← MvPolynomial.C_mul]
        congr 1
        have hcast : ((k * (k - 2) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 2) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
        rw [hcast, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring
      · have hne1 : a.val ≠ c.val + (k - 2) := by omega
        have hG0 : vsiGamma k B a ⟨0, by omega⟩ c = 0 := by
          unfold vsiGamma
          by_cases ha_lt : a.val < k - 1
          · have h0_lt : (0 : ℕ) < k - 1 := by omega
            simp [ha_lt, h0_lt, hc0]
          · have haeq : a.val = k - 1 := by omega
            have h0_lt : (0 : ℕ) < k - 1 := by omega
            have hcne : c.val ≠ 0 + 1 := by omega
            simp [haeq, h0_lt, hcne]
        rw [hG0, zero_mul]
        simp [hne1]
  refine ⟨hmat, ?_⟩
  intro c hsum i hi
  have hentry := congrFun (congrFun (hmat.symm.trans hsum) ⟨0, by omega⟩) ⟨1, by omega⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    nilpOpMat_pow_apply] at hentry
  have h1 : (1 : ℕ) ≠ 0 + (k - 2) := by omega
  have h2 : (1 : ℕ) ≠ 0 + (k - 1) := by omega
  simp only [h1, h2, ↓reduceIte, mul_zero, add_zero] at hentry
  rw [Finset.sum_eq_single i] at hentry
  · simp [hi] at hentry
    exact hentry.symm
  · intro m _ hmne
    have hm1 : 1 ≠ m.val := by
      intro h; apply hmne; ext; omega
    simp [hm1]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ### Part 7: Concrete `k = 4` Riemann, Ricci, scalar, and Weyl tensors -/

private def k4GammaCoeff (a b c : Fin 4) : ℤ :=
  if a.val < 3 ∧ b.val < 3 then
    if a.val + b.val + 2 = 4 ∧ c.val = 0 then 2 else 0
  else if a.val < 3 ∧ b.val = 3 then
    if c.val = a.val + 1 then -2 else 0
  else if a.val = 3 ∧ b.val < 3 then
    if c.val = b.val + 1 then (b.val : ℤ) - 1 else 0
  else 0

private def h1MatZ (a b : Fin 4) : ℤ :=
  if a.val + b.val + 1 = 4 then 1 else 0

private def sum4 (f : Fin 4 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3

private theorem sum4_eq_sum (f : Fin 4 → ℤ) : sum4 f = ∑ i : Fin 4, f i := by
  unfold sum4
  rw [Fin.sum_univ_four]

private def k4GammaLowCoeff (a b c : Fin 4) : ℤ :=
  sum4 fun d => k4GammaCoeff a b d * h1MatZ d c

private def k4StructCoeff (a b c : Fin 4) : ℤ :=
  if a.val < 3 ∧ b.val = 3 ∧ c.val = a.val + 1 then -((a.val + 1 : ℕ) : ℤ)
  else if b.val < 3 ∧ a.val = 3 ∧ c.val = b.val + 1 then ((b.val + 1 : ℕ) : ℤ)
  else 0

private def k4DirDeltaInvC2 (a : Fin 4) : ℤ :=
  if a = 2 then -3 else 0

private def k4DirDeltaInvC3 (a : Fin 4) : ℤ :=
  if a = 3 then -1 else 0

private def k4RiemannC2 (a b c d : Fin 4) : ℤ :=
  k4GammaLowCoeff b c d * k4DirDeltaInvC2 a
    - k4GammaLowCoeff a c d * k4DirDeltaInvC2 b
    + sum4 fun e =>
        k4GammaCoeff b c e * k4GammaLowCoeff a e d
          - k4GammaCoeff a c e * k4GammaLowCoeff b e d
          - k4StructCoeff a b e * k4GammaLowCoeff e c d

private def k4RiemannC3 (a b c d : Fin 4) : ℤ :=
  k4GammaLowCoeff b c d * k4DirDeltaInvC3 a
    - k4GammaLowCoeff a c d * k4DirDeltaInvC3 b

private def k4RicciC2 (b d : Fin 4) : ℤ :=
  sum4 fun a => sum4 fun c => h1MatZ a c * k4RiemannC2 a b d c

private def k4RicciC3 (b d : Fin 4) : ℤ :=
  sum4 fun a => sum4 fun c => h1MatZ a c * k4RiemannC3 a b d c

private def k4ScalarC2 : ℤ :=
  sum4 fun b => sum4 fun d => h1MatZ b d * k4RicciC2 b d

private def k4ScalarC3 : ℤ :=
  sum4 fun b => sum4 fun d => h1MatZ b d * k4RicciC3 b d

private def k4Weyl2C2 (a b c d : Fin 4) : ℤ :=
  2 * k4RiemannC2 a b c d
    + (h1MatZ a c * k4RicciC2 b d - h1MatZ a d * k4RicciC2 b c
      - h1MatZ b c * k4RicciC2 a d + h1MatZ b d * k4RicciC2 a c)

private def k4Weyl2C3 (a b c d : Fin 4) : ℤ :=
  2 * k4RiemannC3 a b c d
    + (h1MatZ a c * k4RicciC3 b d - h1MatZ a d * k4RicciC3 b c
      - h1MatZ b c * k4RicciC3 a d + h1MatZ b d * k4RicciC3 a c)

private theorem h1Mat_eq_cast (a b : Fin 4) :
    h1Mat 4 a b = (h1MatZ a b : ℝ) := by
  unfold h1Mat h1MatZ; split_ifs <;> norm_num

private theorem k4Gamma_eq_coeff (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) :
    k4Gamma F x a b c = (k4GammaCoeff a b c : ℝ) * (k4Delta F x)⁻¹ := by
  unfold k4Gamma k4GammaCoeff
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;>
    first | (ring; done) | exact Or.inl (by norm_num)

private theorem k4GammaLow_eq_coeff (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) :
    k4GammaLow F x a b c = (k4GammaLowCoeff a b c : ℝ) * (k4Delta F x)⁻¹ := by
  unfold k4GammaLow k4GammaLowCoeff
  rw [sum4_eq_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [k4Gamma_eq_coeff, h1Mat_eq_cast]; ring

private theorem k4Struct_eq_coeff (F : ℝ → ℝ) (x : Fin 4 → ℝ) (a b c : Fin 4) :
    k4Struct F x a b c = (k4StructCoeff a b c : ℝ) * (k4Delta F x)⁻¹ := by
  unfold k4Struct k4StructCoeff
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

private theorem k4DirDeriv_const_mul_invDelta (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (x : Fin 4 → ℝ) (hΔ : k4Delta F x ≠ 0) (a : Fin 4) (c : ℝ) :
    k4DirDeriv F a (fun y => c * (k4Delta F y)⁻¹) x =
      c * ((k4DirDeltaInvC2 a : ℝ) / (k4Delta F x) ^ 2 +
        (k4DirDeltaInvC3 a : ℝ) * k4Psi F x / (k4Delta F x) ^ 3) := by
  have hd0 : deriv (fun t : ℝ => c * (k4Delta F (Function.update x 0 t))⁻¹) (x 0) = 0 := by
    have hfun : (fun t : ℝ => c * (k4Delta F (Function.update x 0 t))⁻¹) =
        fun _ => c * (k4Delta F x)⁻¹ := by
      funext t; simp [k4Delta]
    rw [hfun, deriv_const]
  have hd1 : deriv (fun t : ℝ => c * (k4Delta F (Function.update x 1 t))⁻¹) (x 1) = 0 := by
    have hfun : (fun t : ℝ => c * (k4Delta F (Function.update x 1 t))⁻¹) =
        fun _ => c * (k4Delta F x)⁻¹ := by
      funext t; simp [k4Delta]
    rw [hfun, deriv_const]
  have hd2 : deriv (fun t : ℝ => c * (k4Delta F (Function.update x 2 t))⁻¹) (x 2) =
      c * (-3 / (k4Delta F x) ^ 2) := by
    have hfun : (fun t : ℝ => c * (k4Delta F (Function.update x 2 t))⁻¹) =
        fun t => c * (F (x 3) + 3 * t)⁻¹ := by
      funext t; simp [k4Delta]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => F (x 3) + 3 * t) 3 (x 2) := by
      have h3 : HasDerivAt (fun t : ℝ => 3 * t) 3 (x 2) := by
        simpa using (hasDerivAt_id' (x 2)).const_mul (3 : ℝ)
      simpa using h3.const_add (F (x 3))
    have hinv : HasDerivAt (fun t : ℝ => (F (x 3) + 3 * t)⁻¹) (-3 / (k4Delta F x) ^ 2) (x 2) :=
      hlin.inv hΔ
    have hmul : HasDerivAt (fun t : ℝ => c * (F (x 3) + 3 * t)⁻¹)
        (c * (-3 / (k4Delta F x) ^ 2)) (x 2) :=
      hinv.const_mul c
    exact hmul.deriv
  have hd3 : deriv (fun t : ℝ => c * (k4Delta F (Function.update x 3 t))⁻¹) (x 3) =
      c * (-deriv F (x 3) / (k4Delta F x) ^ 2) := by
    have hfun : (fun t : ℝ => c * (k4Delta F (Function.update x 3 t))⁻¹) =
        fun t => c * (F t + 3 * x 2)⁻¹ := by
      funext t; simp [k4Delta]
    rw [hfun]
    have hFd : HasDerivAt F (deriv F (x 3)) (x 3) :=
      (hF.differentiable (by simp) (x 3)).hasDerivAt
    have hadd : HasDerivAt (fun t : ℝ => F t + 3 * x 2) (deriv F (x 3)) (x 3) :=
      hFd.add_const (3 * x 2)
    have hinv : HasDerivAt (fun t : ℝ => (F t + 3 * x 2)⁻¹)
        (-deriv F (x 3) / (k4Delta F x) ^ 2) (x 3) :=
      hadd.inv hΔ
    have hmul : HasDerivAt (fun t : ℝ => c * (F t + 3 * x 2)⁻¹)
        (c * (-deriv F (x 3) / (k4Delta F x) ^ 2)) (x 3) :=
      hinv.const_mul c
    exact hmul.deriv
  fin_cases a
  · simp [k4DirDeriv, hd0, k4DirDeltaInvC2, k4DirDeltaInvC3]
  · simp [k4DirDeriv, hd1, k4DirDeltaInvC2, k4DirDeltaInvC3]
  · change k4DirDeriv F 2 (fun y => c * (k4Delta F y)⁻¹) x =
      c * ((k4DirDeltaInvC2 2 : ℝ) / (k4Delta F x) ^ 2 +
        (k4DirDeltaInvC3 2 : ℝ) * k4Psi F x / (k4Delta F x) ^ 3)
    simp [k4DirDeriv, hd2, k4DirDeltaInvC2, k4DirDeltaInvC3]
  · change k4DirDeriv F 3 (fun y => c * (k4Delta F y)⁻¹) x =
      c * ((k4DirDeltaInvC2 3 : ℝ) / (k4Delta F x) ^ 2 +
        (k4DirDeltaInvC3 3 : ℝ) * k4Psi F x / (k4Delta F x) ^ 3)
    simp only [k4DirDeriv, hd1, hd2, hd3, k4DirDeltaInvC2, k4DirDeltaInvC3, Fin.reduceEq,
      ↓reduceIte, Int.cast_zero, zero_div, zero_add, Int.cast_neg, Int.cast_one]
    unfold k4Psi
    field_simp [hΔ]
    ring

private theorem k4Riemann_eq_decomp (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (x : Fin 4 → ℝ) (hΔ : k4Delta F x ≠ 0) (a b c d : Fin 4) :
    k4Riemann F x a b c d =
      (k4RiemannC2 a b c d : ℝ) / (k4Delta F x) ^ 2 +
        (k4RiemannC3 a b c d : ℝ) * k4Psi F x / (k4Delta F x) ^ 3 := by
  unfold k4Riemann
  have hf1 : (fun y => k4GammaLow F y b c d) = fun y => (k4GammaLowCoeff b c d : ℝ) * (k4Delta F y)⁻¹ :=
    funext fun y => k4GammaLow_eq_coeff F y b c d
  have hf2 : (fun y => k4GammaLow F y a c d) = fun y => (k4GammaLowCoeff a c d : ℝ) * (k4Delta F y)⁻¹ :=
    funext fun y => k4GammaLow_eq_coeff F y a c d
  rw [hf1, hf2, k4DirDeriv_const_mul_invDelta F hF x hΔ a,
    k4DirDeriv_const_mul_invDelta F hF x hΔ b]
  have hsum :
      ∑ e : Fin 4,
        (k4Gamma F x b c e * k4GammaLow F x a e d
          - k4Gamma F x a c e * k4GammaLow F x b e d
          - k4Struct F x a b e * k4GammaLow F x e c d) =
      ((sum4 fun e =>
        k4GammaCoeff b c e * k4GammaLowCoeff a e d
          - k4GammaCoeff a c e * k4GammaLowCoeff b e d
          - k4StructCoeff a b e * k4GammaLowCoeff e c d : ℤ) : ℝ) / (k4Delta F x) ^ 2 := by
    rw [sum4_eq_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [k4Gamma_eq_coeff, k4Gamma_eq_coeff, k4GammaLow_eq_coeff, k4GammaLow_eq_coeff,
      k4GammaLow_eq_coeff, k4Struct_eq_coeff]
    field_simp [hΔ]
  rw [hsum]
  unfold k4RiemannC2 k4RiemannC3
  push_cast
  field_simp [hΔ]
  ring

private theorem k4Ricci_eq_decomp (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (x : Fin 4 → ℝ) (hΔ : k4Delta F x ≠ 0) (b d : Fin 4) :
    k4Ricci F x b d =
      (k4RicciC2 b d : ℝ) / (k4Delta F x) ^ 2 +
        (k4RicciC3 b d : ℝ) * k4Psi F x / (k4Delta F x) ^ 3 := by
  unfold k4Ricci k4RicciC2 k4RicciC3
  simp only [sum4_eq_sum]
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h1Mat_eq_cast, k4Riemann_eq_decomp F hF x hΔ]
  ring

private theorem k4Scalar_eq_decomp (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (x : Fin 4 → ℝ) (hΔ : k4Delta F x ≠ 0) :
    k4Scalar F x =
      (k4ScalarC2 : ℝ) / (k4Delta F x) ^ 2 +
        (k4ScalarC3 : ℝ) * k4Psi F x / (k4Delta F x) ^ 3 := by
  unfold k4Scalar k4ScalarC2 k4ScalarC3
  simp only [sum4_eq_sum]
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [h1Mat_eq_cast, k4Ricci_eq_decomp F hF x hΔ]
  ring

private theorem k4Weyl_eq_decomp (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (x : Fin 4 → ℝ) (hΔ : k4Delta F x ≠ 0) (a b c d : Fin 4) :
    k4Weyl F x a b c d =
      ((k4Weyl2C2 a b c d : ℝ) / 2) / (k4Delta F x) ^ 2 +
        ((k4Weyl2C3 a b c d : ℝ) / 2) * k4Psi F x / (k4Delta F x) ^ 3 := by
  unfold k4Weyl k4Weyl2C2 k4Weyl2C3
  rw [k4Riemann_eq_decomp F hF x hΔ, k4Ricci_eq_decomp F hF x hΔ, k4Ricci_eq_decomp F hF x hΔ,
    k4Ricci_eq_decomp F hF x hΔ, k4Ricci_eq_decomp F hF x hΔ,
    h1Mat_eq_cast, h1Mat_eq_cast, h1Mat_eq_cast, h1Mat_eq_cast]
  push_cast
  ring

private def isUnorderedPair (a b x y : Fin 4) : Bool :=
  (a == x && b == y) || (a == y && b == x)

private def isWeylOrbit (a b c d : Fin 4) : Bool :=
  (a != b) && (c != d) &&
    ((isUnorderedPair a b 1 3 && isUnorderedPair c d 1 3) ||
     (isUnorderedPair a b 0 3 && isUnorderedPair c d 2 3) ||
     (isUnorderedPair a b 2 3 && isUnorderedPair c d 0 3) ||
     (isUnorderedPair a b 1 2 && isUnorderedPair c d 2 3) ||
     (isUnorderedPair a b 2 3 && isUnorderedPair c d 1 2))

private theorem pair_finset_eq_of_isUnorderedPair {a b x y : Fin 4}
    (h : isUnorderedPair a b x y = true) : ({a, b} : Finset (Fin 4)) = {x, y} := by
  unfold isUnorderedPair at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm a b

private theorem k4_ricci_zero_bool :
    (List.finRange 4).all (fun b =>
      (List.finRange 4).all (fun d =>
        (b == 1 && d == 3) || (b == 3 && d == 1) || (b == 2 && d == 2) ||
        (b == 2 && d == 3) || (b == 3 && d == 2) ||
        (k4RicciC2 b d == 0 && k4RicciC3 b d == 0))) = true := by
  decide

private theorem k4_weyl_zero_bool :
    (List.finRange 4).all (fun a =>
      (List.finRange 4).all (fun b =>
        (List.finRange 4).all (fun c =>
          (List.finRange 4).all (fun d =>
            isWeylOrbit a b c d || (k4Weyl2C2 a b c d == 0 && k4Weyl2C3 a b c d == 0))))) = true := by
  decide

private theorem k4_rational_identities_core :
    (k4RiemannC2 0 2 2 3 = 2 ∧ k4RiemannC3 0 2 2 3 = 0) ∧
    (k4RiemannC2 0 3 1 3 = 2 ∧ k4RiemannC3 0 3 1 3 = 0) ∧
    (k4RiemannC2 1 2 1 3 = 2 ∧ k4RiemannC3 1 2 1 3 = 0) ∧
    (k4RiemannC2 0 3 2 3 = 0 ∧ k4RiemannC3 0 3 2 3 = 2) ∧
    (k4RiemannC2 1 3 1 3 = 0 ∧ k4RiemannC3 1 3 1 3 = 2) ∧
    (k4RicciC2 1 3 = 4 ∧ k4RicciC3 1 3 = 0) ∧
    (k4RicciC2 3 1 = 4 ∧ k4RicciC3 3 1 = 0) ∧
    (k4RicciC2 2 2 = 4 ∧ k4RicciC3 2 2 = 0) ∧
    (k4RicciC2 2 3 = 0 ∧ k4RicciC3 2 3 = 2) ∧
    (k4RicciC2 3 2 = 0 ∧ k4RicciC3 3 2 = 2) ∧
    (∀ b d : Fin 4,
      (b, d) ≠ (1, 3) → (b, d) ≠ (3, 1) → (b, d) ≠ (2, 2) →
      (b, d) ≠ (2, 3) → (b, d) ≠ (3, 2) → k4RicciC2 b d = 0 ∧ k4RicciC3 b d = 0) ∧
    (k4ScalarC2 = 0 ∧ k4ScalarC3 = 0) ∧
    (k4Weyl2C2 1 3 1 3 = 0 ∧ k4Weyl2C3 1 3 1 3 = 4) ∧
    (k4Weyl2C2 0 3 2 3 = 0 ∧ k4Weyl2C3 0 3 2 3 = 2) ∧
    (k4Weyl2C2 1 2 2 3 = 0 ∧ k4Weyl2C3 1 2 2 3 = 2) ∧
    (k4Weyl2C2 0 2 2 3 = 0 ∧ k4Weyl2C3 0 2 2 3 = 0) ∧
    (k4Weyl2C2 0 3 1 3 = 0 ∧ k4Weyl2C3 0 3 1 3 = 0) ∧
    (k4Weyl2C2 1 2 1 3 = 0 ∧ k4Weyl2C3 1 2 1 3 = 0) ∧
    (∀ a b c d : Fin 4, isWeylOrbit a b c d = false →
      k4Weyl2C2 a b c d = 0 ∧ k4Weyl2C3 a b c d = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro b d h1 h2 h3 h4 h5
    have hbd := List.all_eq_true.mp (List.all_eq_true.mp k4_ricci_zero_bool b (List.mem_finRange b))
      d (List.mem_finRange d)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbd
    rcases hbd with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | h0)
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact absurd rfl h5
    · exact h0
  · intro a b c d hfalse
    have h := List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp
          (List.all_eq_true.mp k4_weyl_zero_bool a (List.mem_finRange a))
          b (List.mem_finRange b))
        c (List.mem_finRange c))
      d (List.mem_finRange d)
    simp only [hfalse, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    exact h

private theorem k4_rational_identities :
    (k4RiemannC2 0 2 2 3 = 2 ∧ k4RiemannC3 0 2 2 3 = 0) ∧
    (k4RiemannC2 0 3 1 3 = 2 ∧ k4RiemannC3 0 3 1 3 = 0) ∧
    (k4RiemannC2 1 2 1 3 = 2 ∧ k4RiemannC3 1 2 1 3 = 0) ∧
    (k4RiemannC2 0 3 2 3 = 0 ∧ k4RiemannC3 0 3 2 3 = 2) ∧
    (k4RiemannC2 1 3 1 3 = 0 ∧ k4RiemannC3 1 3 1 3 = 2) ∧
    (k4RicciC2 1 3 = 4 ∧ k4RicciC3 1 3 = 0) ∧
    (k4RicciC2 3 1 = 4 ∧ k4RicciC3 3 1 = 0) ∧
    (k4RicciC2 2 2 = 4 ∧ k4RicciC3 2 2 = 0) ∧
    (k4RicciC2 2 3 = 0 ∧ k4RicciC3 2 3 = 2) ∧
    (k4RicciC2 3 2 = 0 ∧ k4RicciC3 3 2 = 2) ∧
    (∀ b d : Fin 4,
      (b, d) ≠ (1, 3) → (b, d) ≠ (3, 1) → (b, d) ≠ (2, 2) →
      (b, d) ≠ (2, 3) → (b, d) ≠ (3, 2) → k4RicciC2 b d = 0 ∧ k4RicciC3 b d = 0) ∧
    (k4ScalarC2 = 0 ∧ k4ScalarC3 = 0) ∧
    (k4Weyl2C2 1 3 1 3 = 0 ∧ k4Weyl2C3 1 3 1 3 = 4) ∧
    (k4Weyl2C2 0 3 2 3 = 0 ∧ k4Weyl2C3 0 3 2 3 = 2) ∧
    (k4Weyl2C2 1 2 2 3 = 0 ∧ k4Weyl2C3 1 2 2 3 = 2) ∧
    (k4Weyl2C2 0 2 2 3 = 0 ∧ k4Weyl2C3 0 2 2 3 = 0) ∧
    (k4Weyl2C2 0 3 1 3 = 0 ∧ k4Weyl2C3 0 3 1 3 = 0) ∧
    (k4Weyl2C2 1 2 1 3 = 0 ∧ k4Weyl2C3 1 2 1 3 = 0) ∧
    (∀ a b c d : Fin 4,
      (a = b ∨ c = d ∨
        ((({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 3}, {1, 3}) ∧
         (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({0, 3}, {2, 3}) ∧
         (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {0, 3}) ∧
         (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 2}, {2, 3}) ∧
         (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {1, 2}))) →
      k4Weyl2C2 a b c d = 0 ∧ k4Weyl2C3 a b c d = 0) := by
  rcases k4_rational_identities_core with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, ?_⟩
  intro a b c d hcond
  refine h19 a b c d ?_
  by_contra htrue
  have horb : isWeylOrbit a b c d = true := Bool.eq_true_of_not_eq_false htrue
  unfold isWeylOrbit at horb
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at horb
  rcases horb with ⟨⟨hab, hcd⟩, hcases⟩
  rcases hcond with rfl | rfl | ⟨hn1, hn2, hn3, hn4, hn5⟩
  · exact hab rfl
  · exact hcd rfl
  · rcases hcases with (((⟨p1, p2⟩ | ⟨p1, p2⟩) | ⟨p1, p2⟩) | ⟨p1, p2⟩) | ⟨p1, p2⟩
    · exact hn1 (Prod.ext (pair_finset_eq_of_isUnorderedPair p1) (pair_finset_eq_of_isUnorderedPair p2))
    · exact hn2 (Prod.ext (pair_finset_eq_of_isUnorderedPair p1) (pair_finset_eq_of_isUnorderedPair p2))
    · exact hn3 (Prod.ext (pair_finset_eq_of_isUnorderedPair p1) (pair_finset_eq_of_isUnorderedPair p2))
    · exact hn4 (Prod.ext (pair_finset_eq_of_isUnorderedPair p1) (pair_finset_eq_of_isUnorderedPair p2))
    · exact hn5 (Prod.ext (pair_finset_eq_of_isUnorderedPair p1) (pair_finset_eq_of_isUnorderedPair p2))

private theorem proposition_6_1_k4_weyl_proof : proposition_6_1_k4_weyl_stmt := by
  intro F hF
  have hrat := k4_rational_identities
  rcases hrat with ⟨hR1, hR2, hR3, hR4, hR5, hRic1, hRic2, hRic3, hRic4, hRic5, hRic0, hSc,
    hW1, hW2, hW3, hW4, hW5, hW6, hW0⟩
  have hpt : ∀ x : Fin 4 → ℝ, k4Delta F x ≠ 0 →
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
      (∀ b d : Fin 4,
        (b, d) ≠ (1, 3) → (b, d) ≠ (3, 1) → (b, d) ≠ (2, 2) →
        (b, d) ≠ (2, 3) → (b, d) ≠ (3, 2) → k4Ricci F x b d = 0) ∧
      k4Scalar F x = 0 ∧
      k4Weyl F x 1 3 1 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 0 3 2 3 = k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 1 2 2 3 = k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 0 2 2 3 = 0 ∧
      k4Weyl F x 0 3 1 3 = 0 ∧
      k4Weyl F x 1 2 1 3 = 0 ∧
      (∀ a b c d : Fin 4,
        (a = b ∨ c = d ∨
          ((({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 3}, {1, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({0, 3}, {2, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {0, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 2}, {2, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {1, 2}))) →
        k4Weyl F x a b c d = 0) := by
    intro x hΔ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k4Riemann_eq_decomp F hF x hΔ, hR1.1, hR1.2]; simp
    · rw [k4Riemann_eq_decomp F hF x hΔ, hR2.1, hR2.2]; simp
    · rw [k4Riemann_eq_decomp F hF x hΔ, hR3.1, hR3.2]; simp
    · rw [k4Riemann_eq_decomp F hF x hΔ, hR4.1, hR4.2]; simp
    · rw [k4Riemann_eq_decomp F hF x hΔ, hR5.1, hR5.2]; simp
    · rw [k4Ricci_eq_decomp F hF x hΔ, hRic1.1, hRic1.2]; simp
    · rw [k4Ricci_eq_decomp F hF x hΔ, hRic2.1, hRic2.2]; simp
    · rw [k4Ricci_eq_decomp F hF x hΔ, hRic3.1, hRic3.2]; simp
    · rw [k4Ricci_eq_decomp F hF x hΔ, hRic4.1, hRic4.2]; simp
    · rw [k4Ricci_eq_decomp F hF x hΔ, hRic5.1, hRic5.2]; simp
    · intro b d h1 h2 h3 h4 h5
      obtain ⟨hc2, hc3⟩ := hRic0 b d h1 h2 h3 h4 h5
      rw [k4Ricci_eq_decomp F hF x hΔ, hc2, hc3]; simp
    · rw [k4Scalar_eq_decomp F hF x hΔ, hSc.1, hSc.2]; simp
    · rw [k4Weyl_eq_decomp F hF x hΔ, hW1.1, hW1.2]; norm_num
    · rw [k4Weyl_eq_decomp F hF x hΔ, hW2.1, hW2.2]; norm_num
    · rw [k4Weyl_eq_decomp F hF x hΔ, hW3.1, hW3.2]; norm_num
    · rw [k4Weyl_eq_decomp F hF x hΔ, hW4.1, hW4.2]; simp
    · rw [k4Weyl_eq_decomp F hF x hΔ, hW5.1, hW5.2]; simp
    · rw [k4Weyl_eq_decomp F hF x hΔ, hW6.1, hW6.2]; simp
    · intro a b c d hcond
      obtain ⟨hc2, hc3⟩ := hW0 a b c d hcond
      rw [k4Weyl_eq_decomp F hF x hΔ, hc2, hc3]; simp
  refine ⟨hpt, ?_⟩
  intro U hU ⟨x₀, hx₀⟩ hΔU
  by_cases hpsi : k4Psi F x₀ ≠ 0
  · refine ⟨x₀, hx₀, ?_⟩
    rw [(hpt x₀ (hΔU x₀ hx₀)).2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hΔ := hΔU x₀ hx₀
    exact div_ne_zero (mul_ne_zero (by norm_num) hpsi) (pow_ne_zero 3 hΔ)
  · push Not at hpsi
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU x₀ hx₀
    let x₁ : Fin 4 → ℝ := Function.update x₀ 1 (x₀ 1 + ε / 2)
    have hx₁ : x₁ ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      by_cases hi : i = 1
      · subst hi
        simp only [x₁, Function.update_self, Real.dist_eq]
        have : x₀ 1 + ε / 2 - x₀ 1 = ε / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      · simp [x₁, Function.update_of_ne hi, hε]
    refine ⟨x₁, hx₁, ?_⟩
    have hΔ₁ := hΔU x₁ hx₁
    rw [(hpt x₁ hΔ₁).2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hpsi₁ : k4Psi F x₁ ≠ 0 := by
      unfold k4Psi at hpsi ⊢
      simp only [x₁, Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
      linarith
    exact div_ne_zero (mul_ne_zero (by norm_num) hpsi₁) (pow_ne_zero 3 hΔ₁)

end VSIHelpers

/-- Proof of **Proposition 6.1(1)** (all-orders VSI obstruction for `k ≥ 4`). -/
public theorem proposition_6_1_vsi_all_orders : proposition_6_1_vsi_all_orders_stmt := by
  intro k hk R _ _ B
  exact ⟨eFrame_bracket hk B, vsiGamma_torsion_free hk B, vsiGamma_metric_compat hk B,
    fun m idx _ => weightedDeg_covDerivR hk B m idx,
    fun _ _ L P h => completeContraction_eq_zero hk B L P h,
    fun r hr => curvOpMatrix_trace_zero hk B r hr,
    curvOpMatrix_nilpotent hk B⟩

/-- Proof of **Proposition 6.1** concrete `C^∞` base realization on `Ω_F`. -/
public theorem proposition_6_1_smooth_base : proposition_6_1_smooth_base_stmt :=
  proposition_6_1_smooth_base_proof

/-- Proof of **Proposition 6.1(2)** (exact `∇Λ` nilpotent blowup and `c₁ = 0`). -/
public theorem proposition_6_1_nabla_lambda : proposition_6_1_nabla_lambda_stmt :=
  proposition_6_1_nabla_lambda_proof

/-- Proof of **Proposition 6.1(3)** (concrete `k = 4` Riemann, Ricci, scalar, and Weyl tensors). -/
public theorem proposition_6_1_k4_weyl : proposition_6_1_k4_weyl_stmt :=
  proposition_6_1_k4_weyl_proof

end ProjectiveLO.Proofs

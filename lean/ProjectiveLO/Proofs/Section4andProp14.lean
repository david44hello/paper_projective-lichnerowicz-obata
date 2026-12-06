-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Proofs of Theorems 4.2 & 4.3 (Single-Block Maximum Principle) and Proposition 1.4 (2D Lorentzian Core)
-/

public section

namespace ProjectiveLO.Proofs

open scoped Matrix
open ProjectiveLO.VSIBlock
open ProjectiveLO.CoreEngines
open ProjectiveLO.Paper

private lemma bmNilpCoord_mulVec_last (k : ℕ) (hk : 2 ≤ k) (Δ : ℝ) (x v : Fin k → ℝ) :
    (bmNilpCoord k Δ x *ᵥ v) ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun col _ => ?_
  have h0 : bmNilpCoord k Δ x ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ col = 0 := by
    unfold bmNilpCoord
    have h1 : ¬ ((k - 1) + 1 = k - 1) := by omega
    have h2 : ¬ ((k - 1) + 1 < k - 1) := by omega
    have h3 : ¬ (col.val = (k - 1) + 1) := by omega
    split_ifs <;> simp_all
  rw [h0, zero_mul]

private lemma bmShift_pow_mulVec_last (k : ℕ) (hk : 2 ≤ k) (Δ μ : ℝ) (x w : Fin k → ℝ) :
    ∀ d : ℕ,
      (((μ • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) ^ d) *ᵥ w)
        ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ =
      μ ^ d * w ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
  intro d
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep :
        ∀ v : Fin k → ℝ,
          ((μ • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) *ᵥ v)
            ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ =
          μ * v ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
      intro v
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, bmNilpCoord_mulVec_last k hk Δ x v, add_zero]
    rw [hstep, ih, pow_succ']
    ring

private lemma evalPolyMat_bmShift_last (k : ℕ) (hk : 2 ≤ k) (Δ μ : ℝ) (x w : Fin k → ℝ)
    (p : Polynomial ℝ) :
    (evalPolyMat p (μ • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) *ᵥ w)
      ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ =
    p.eval μ * w ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
  unfold evalPolyMat
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply, Polynomial.eval_add, ihp, ihq]
    ring
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      bmShift_pow_mulVec_last k hk Δ μ x w n]
    ring

private lemma bmNilpCoord_mulVec_of_last_zero (k : ℕ) (hk : 2 ≤ k) (Δ : ℝ) (x v : Fin k → ℝ)
    (hv : v ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0) (row : Fin k) :
    (bmNilpCoord k Δ x *ᵥ v) row =
      if h : row.val + 1 < k - 1 then v ⟨row.val + 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ col : Fin k, bmNilpCoord k Δ x row col * v col =
        ∑ col : Fin k,
          (if col.val = row.val + 1 ∧ col.val < k - 1 then v col else 0) := by
    refine Finset.sum_congr rfl fun col _ => ?_
    by_cases hcol : col.val = k - 1
    · have hceq : col = ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext hcol
      rw [hceq, hv, mul_zero]
      have : ¬ col.val < k - 1 := by omega
      simp
    · unfold bmNilpCoord
      have hlt : col.val < k - 1 := by omega
      simp [hcol, hlt]
  rw [hsum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨row.val + 1, by omega⟩]
    · simp [h]
    · intro col _ hne
      have hne' : col.val ≠ row.val + 1 := fun heq => hne (Fin.ext heq)
      exact ite_eq_right_iff.mpr (fun h' => absurd h'.1 hne')
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun col _ => ?_
    exact ite_eq_right_iff.mpr (fun h' => by omega)

private lemma bmNilpCoord_pow_mulVec_of_last_zero (k : ℕ) (hk : 2 ≤ k) (Δ : ℝ) (x : Fin k → ℝ) :
    ∀ (m : ℕ) (v : Fin k → ℝ),
      v ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0 →
      ∀ row : Fin k,
        ((bmNilpCoord k Δ x) ^ m *ᵥ v) row =
          if h : row.val + m < k - 1 then v ⟨row.val + m, by omega⟩ else 0 := by
  intro m
  induction m with
  | zero =>
    intro v hv row
    by_cases h : row.val < k - 1
    · simp [h]
    · have hreq : row = ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      simp [hreq, hv]
  | succ m ih =>
    intro v hv row
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hv' : ((bmNilpCoord k Δ x) ^ m *ᵥ v)
        ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0 := by
      rw [ih v hv]
      have : ¬ ((k - 1) + m < k - 1) := by omega
      simp
    rw [bmNilpCoord_mulVec_of_last_zero k hk Δ x _ hv' row]
    split_ifs with h1 h2
    · rw [ih v hv]
      have h2' : row.val + 1 + m < k - 1 := by omega
      simp only [h2', ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · rw [ih v hv]
      have h2' : ¬ (row.val + 1 + m < k - 1) := by omega
      simp [h2']
    · exfalso; omega
    · rfl

private lemma bmNilpCoord_pow_km1_mulVec (k : ℕ) (hk : 2 ≤ k) (Δ : ℝ) (x w : Fin k → ℝ) :
    (bmNilpCoord k Δ x) ^ (k - 1) *ᵥ w = (lastCoord k w * Δ) • basisVec k 0 := by
  have hkpos : 0 < k := by omega
  have hkm1 : k - 1 = (k - 2) + 1 := by omega
  rw [hkm1, pow_succ, ← Matrix.mulVec_mulVec]
  set v : Fin k → ℝ := bmNilpCoord k Δ x *ᵥ w
  have hv_last : v ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ = 0 :=
    bmNilpCoord_mulVec_last k hk Δ x w
  have hv_km2 : v ⟨k - 2, by omega⟩ = w ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ * Δ := by
    simp only [v, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩]
    · unfold bmNilpCoord
      have heq : (k - 2) + 1 = k - 1 := by omega
      simp [heq, mul_comm]
    · intro col _ hne
      have hcol : col.val ≠ k - 1 := fun h => hne (Fin.ext h)
      unfold bmNilpCoord
      have hne2 : col.val ≠ (k - 2) + 1 := by omega
      simp [hcol, hne2]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  ext row
  rw [bmNilpCoord_pow_mulVec_of_last_zero k hk Δ x (k - 2) v hv_last row]
  simp only [Pi.smul_apply, smul_eq_mul, basisVec, lastCoord, hkpos, ↓reduceDIte]
  by_cases hr : row.val = 0
  · have hlt : row.val + (k - 2) < k - 1 := by omega
    simp only [hlt, ↓reduceDIte, ite_eq_left_iff.mpr (fun hc => absurd hr hc), mul_one]
    have hidx : (⟨row.val + (k - 2), by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, hv_km2]
  · have hnlt : ¬ (row.val + (k - 2) < k - 1) := by omega
    simp [hnlt, hr]

private lemma bmMetric_mulVec_basis0 (k : ℕ) (hk : 2 ≤ k) (ε Δ : ℝ) (x : Fin k → ℝ) :
    bmMetric k ε Δ x *ᵥ basisVec k 0 = (ε * Δ) • basisVec k (k - 1) := by
  have h1 : bmCoframe k Δ x *ᵥ basisVec k 0 = basisVec k 0 := by
    ext row
    simp only [Matrix.mulVec, dotProduct, basisVec]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, mul_one]
      unfold bmCoframe
      by_cases hr : row.val = 0
      · have hreq : row = ⟨0, by omega⟩ := Fin.ext hr
        have hne : ¬ (0 = k - 1) := by omega
        simp [hreq, hne]
      · have hne : row ≠ ⟨0, by omega⟩ := fun h => hr (congrArg Fin.val h)
        have h0ne : ¬ ((0 : ℕ) = k - 1) := by omega
        have hk1 : k - 1 ≠ 0 := by omega
        by_cases hr2 : row.val = k - 1
        · simp [hr2, h0ne, hk1]
        · simp [hr2, hne, h0ne, hr]
    · intro col _ hne
      have hc : col.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hc]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h2 : Matrix.of (h1Mat k) *ᵥ basisVec k 0 = basisVec k (k - 1) := by
    ext row
    simp only [Matrix.mulVec, dotProduct, basisVec, Matrix.of_apply, h1Mat]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, mul_one, add_zero]
      by_cases hr : row.val = k - 1
      · have hsum : k - 1 + 1 = k := by omega
        simp [hr, hsum]
      · have hsum : row.val + 1 ≠ k := by omega
        simp [hr, hsum]
    · intro col _ hne
      have hc : col.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hc]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h3 : (bmCoframe k Δ x)ᵀ *ᵥ basisVec k (k - 1) = Δ • basisVec k (k - 1) := by
    ext row
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisVec, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp only [↓reduceIte, mul_one]
      unfold bmCoframe
      simp
    · intro col _ hne
      have hc : col.val ≠ k - 1 := fun h => hne (Fin.ext h)
      simp [hc]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  unfold bmMetric
  rw [Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    h1, h2, h3, smul_smul]

/-- Proof of Theorems 4.2 and 4.3 (single-block evaluation, realness/conjugate-pair positivity,
and compact-level-set maximum principle). -/
theorem theorem_4_2_and_4_3_single_block_max_principle :
    theorem_4_2_and_4_3_single_block_max_principle_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: exact single-block evaluation
    intro k hk ε Δ ρ0 c x w χrem
    have hkpos : 0 < k := by omega
    rw [bmNilpCoord_pow_km1_mulVec k hk Δ x w, Matrix.mulVec_smul,
      bmMetric_mulVec_basis0 k hk ε Δ x, smul_smul, dotProduct_smul, smul_eq_mul]
    have hdot :
        dotProduct
          (evalPolyMat χrem ((ρ0 + c) • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) *ᵥ w)
          (basisVec k (k - 1)) =
        (evalPolyMat χrem ((ρ0 + c) • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) *ᵥ w)
          ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ := by
      simp only [dotProduct, basisVec]
      rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩]
      · simp
      · intro j _ hne
        have hj : j.val ≠ k - 1 := fun h => hne (Fin.ext h)
        simp [hj]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hdot, evalPolyMat_bmShift_last k hk Δ (ρ0 + c) x w χrem]
    unfold lastCoord
    simp only [hkpos, ↓reduceDIte]
    ring
  · -- Part 2a: realness/nonvanishing of χ_rem(μ₀)
    intro χrem μ0 hne heq
    apply hne
    change (χrem.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ μ0) = 0
    rw [Polynomial.eval_map_apply, heq, map_zero]
  · -- Part 2b: complex-conjugate pair contribution |μ₀ - μ|² > 0
    intro μ0 μ him
    have hconj : starRingEnd ℂ ((μ0 : ℂ) - μ) = (μ0 : ℂ) - starRingEnd ℂ μ := by
      simp [map_sub]
    constructor
    · rw [← hconj, Complex.mul_conj]
    · apply Complex.normSq_pos.mpr
      intro hzero
      have := congrArg Complex.im hzero
      simp at this
      exact him this
  · -- Part 3: compact-level-set maximum principle contradiction
    intro K _ _ J p0 k1 hk1 hcont hpos hpert
    obtain ⟨q, -, hqmax⟩ := isCompact_univ.exists_isMaxOn ⟨p0, Set.mem_univ p0⟩ hcont.continuousOn
    have hJq : 0 < J q := lt_of_lt_of_le hpos (hqmax (Set.mem_univ p0))
    obtain ⟨Cq, Δq, ε, γ, hCq, hΔq, hε, hJq_eq, hγ⟩ := hpert q hJq
    have ht_mem : ε / 2 ∈ Set.Ico (0 : ℝ) ε := ⟨by linarith, by linarith⟩
    have hγval := hγ (ε / 2) ht_mem
    have hle : J (γ (ε / 2)) ≤ J q := hqmax (Set.mem_univ _)
    have hk1_pos : (0 : ℝ) < ((k1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k1 - 1 by omega)
    have hgt : Δq < Δq + ((k1 - 1 : ℕ) : ℝ) * (ε / 2) := by nlinarith
    have hsq : Δq ^ 2 < (Δq + ((k1 - 1 : ℕ) : ℝ) * (ε / 2)) ^ 2 := by nlinarith
    have hstrict : J q < J (γ (ε / 2)) := by
      rw [hJq_eq, hγval]
      exact mul_lt_mul_of_pos_left hsq hCq
    linarith

/-- Proof of Proposition 1.4 (2D Lorentzian surface algebraic, torus, flow-growth,
rank-1 exactness, and Koszul symmetry-swap core). -/
theorem proposition_1_4_lorentzian_surface_core :
    proposition_1_4_lorentzian_surface_core_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Null-basis commutator [J₀, S(b, c)] ≠ 0 and κ = 0
    intro b c hbc
    have hcomm : matComm J0_2 (S2 b c) = !![0, 2 * b; -(2 * c), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matComm, J0_2, S2] <;> ring
    constructor
    · intro hzero
      rw [hcomm] at hzero
      rcases hbc with hb | hc
      · have := congrFun (congrFun hzero 0) 1
        simp at this
        exact hb this
      · have := congrFun (congrFun hzero 1) 0
        simp at this
        exact hc this
    · intro κ hκ
      have hsc : matComm (κ • J0_2) (S2 b c) = κ • matComm J0_2 (S2 b c) := by
        simp [matComm, smul_sub]
      rw [hsc, hcomm] at hκ
      rcases hbc with hb | hc
      · have := congrFun (congrFun hκ 0) 1
        simp at this
        rcases this with h1 | h2
        · exact h1
        · exact absurd h2 hb
      · have := congrFun (congrFun hκ 1) 0
        simp at this
        rcases this with h1 | h2
        · exact h1
        · exact absurd h2 hc
  · -- 2a. Case bc > 0: real eigenvalues ±√(bc), orthogonal eigenlines, opposite signs
    intro b c hbc
    refine ⟨Real.sqrt (b * c), Real.sqrt_pos.mpr hbc, Real.sq_sqrt (le_of_lt hbc), ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact (Real.mul_self_sqrt (le_of_lt hbc)).symm
      · simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · ext i
      fin_cases i
      · simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact (Real.mul_self_sqrt (le_of_lt hbc)).symm
      · simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · simp [gNull2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · have hcalc :
          dotProduct ![Real.sqrt (b * c), c] (gNull2 *ᵥ ![Real.sqrt (b * c), c]) *
            dotProduct ![-Real.sqrt (b * c), c] (gNull2 *ᵥ ![-Real.sqrt (b * c), c]) =
          -(4 * (Real.sqrt (b * c)) ^ 2 * c ^ 2) := by
        simp [gNull2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hcalc, Real.sq_sqrt (le_of_lt hbc)]
      have hc0 : c ≠ 0 := by intro hc; subst hc; simp at hbc
      have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
      nlinarith
  · -- 2b. Case bc < 0: opposite signs of c and b
    intro b c hbc
    rcases mul_neg_iff.mp hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact Or.inr ⟨hc, hb⟩
    · exact Or.inl ⟨hc, hb⟩
  · -- 2c. Case bc = 0: S² = 0
    intro b c hbc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, S2, Matrix.mul_apply, Fin.sum_univ_two, hbc, mul_comm]
  · -- 3. Flat-torus periodicity ⇒ B = 0
    intro B c0 γ1 γ2 hdet h1 h2
    have hv1 : B *ᵥ γ1 = 0 := by
      have := h1 0
      simp only [zero_add, Matrix.mulVec_zero] at this
      have hsub := congrArg (fun u => u - c0) this
      simpa using hsub
    have hv2 : B *ᵥ γ2 = 0 := by
      have := h2 0
      simp only [zero_add, Matrix.mulVec_zero] at this
      have hsub := congrArg (fun u => u - c0) this
      simpa using hsub
    ext i j
    have heq1 : B i 0 * γ1 0 + B i 1 * γ1 1 = 0 := by
      have := congrFun hv1 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have heq2 : B i 0 * γ2 0 + B i 1 * γ2 1 = 0 := by
      have := congrFun hv2 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    fin_cases j
    · have h0 : B i 0 * (γ1 0 * γ2 1 - γ1 1 * γ2 0) = 0 := by linear_combination γ2 1 * heq1 - γ1 1 * heq2
      exact (mul_eq_zero.mp h0).resolve_right hdet
    · have h1' : B i 1 * (γ1 0 * γ2 1 - γ1 1 * γ2 0) = 0 := by linear_combination γ1 0 * heq2 - γ2 0 * heq1
      exact (mul_eq_zero.mp h1').resolve_right hdet
  · -- 4. Complete flow linear growth contradiction ⇒ c₀ = 0
    intro f σ c0 hσ ⟨M, hM⟩ hf
    by_contra hc0
    have hc2 : 0 < c0 ^ 2 := sq_pos_of_ne_zero hc0
    set t : ℝ := σ * (|f 0| + |M| + 1) / c0 ^ 2
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
    have hft : f t = f 0 + (|f 0| + |M| + 1) := by
      rw [hf t]
      have : t * σ * c0 ^ 2 = |f 0| + |M| + 1 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt hc2)]
        linear_combination (|f 0| + |M| + 1) * hσ2
      linarith
    have hbd := hM t
    rw [hft] at hbd
    have h1 : f 0 + (|f 0| + |M| + 1) ≤ |f 0 + (|f 0| + |M| + 1)| := le_abs_self _
    have h2 : -|f 0| ≤ f 0 := neg_abs_le (f 0)
    have h3 : M ≤ |M| := le_abs_self M
    linarith
  · -- 5. Symmetric rank-1 vanishing
    intro V α γ w hw hsym u
    have hww : γ w * α w + α w * γ w = 0 := hsym w w
    rw [hw] at hww
    have hγw : γ w = 0 := by linarith
    have huw : γ u * α w + α u * γ w = 0 := hsym u w
    rw [hw, hγw] at huw
    linarith
  · -- 6. Koszul symmetry-swap vanishing
    intro V T hsym hkos X Y Z
    have h1 := hkos X Y Z
    have h2 := hkos X Z Y
    have hs1 := hsym X Y Z
    linarith

end ProjectiveLO.Proofs

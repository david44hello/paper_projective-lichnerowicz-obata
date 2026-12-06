-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
import ProjectiveLO.Proofs.Section2and3
import ProjectiveLO.Proofs.Section4andProp14
import ProjectiveLO.Proofs.Section5

/-!
# Proofs of Theorem 1.1 and Corollary 1.3 (Global Closed-Manifold Closure)

Assembles the contradiction of Theorem 1.1 and the three parts of Corollary 1.3
by directly invoking four unconditional engine results (`lemma_3_1.1`,
`theorem_4_2_and_4_3.2.2.2`, `section_5_1.2.2.1`/`.2.2.2.2.2`, and `section_5_2.2.1`)
together with the explicitly named `ExternalLiterature`, `SmoothD2Bridge`, and
`Corollary13Context` structures.
-/

public section

namespace ProjectiveLO.Proofs

open ProjectiveLO.CoreEngines
open ProjectiveLO.GlobalModel
open ProjectiveLO.Paper

/-- Proof of Theorem 1.1 (affine projective Lichnerowicz--Obata conjecture in every
indefinite signature), executing the full Sections 2–5 deduction from the unconditional
core engines and the explicit external-literature and smooth-manifold bridge hypotheses. -/
theorem theorem_1_1_main : theorem_1_1_main_stmt := by
  intro L M hind hbridge v hv
  have hdim_ge2 : 2 ≤ M.dim := by
    have h1 := hind.1
    have h2 := hind.2
    unfold ClosedConnectedManifold.dim
    omega
  by_cases hdim2 : M.dim = 2
  · exact L.matveev_2012_dim2 M hind hdim2 v hv
  · have hdim3 : 3 ≤ M.dim := by omega
    by_cases hdeg1 : M.degMobility = 1
    · exact L.deg_one_affine M hdeg1 v hv
    · by_cases hdeg3 : 3 ≤ M.degMobility
      · exact L.kiosak_matveev_mounoud_ge3 M hind hdim3 hdeg3 v hv
      · have hdeg2 : M.degMobility = 2 := by
          have hpos := M.degMobility_pos
          omega
        by_contra hnotaff
        let B : SmoothD2Bridge M v := hbridge v hv hnotaff hdim3 hdeg2
        -- Step 1 (Lemma 3.1): lock Q = .logistic
        have hQ : B.canonQuad = .logistic :=
          (lemma_3_1_spectral_riccati_and_bezout.1 B.canonQuad B.boundedTraj
            B.boundedTraj_ode B.boundedTraj_nonconst B.boundedTraj_bdd).1
        -- Step 2 (Theorem 4.2): eliminate every non-constant real Jordan block k₁ ≥ 2
        have hk1 : B.k1 = 1 := by
          by_contra hk1_ne
          have hk1_ge2 : 2 ≤ B.k1 := by
            have := B.k1_pos
            omega
          obtain ⟨K, tK, cK, J, p0, hJcont, hJpos, hJpert⟩ := B.jordanLevelData hQ hk1_ge2
          exact theorem_4_2_and_4_3_single_block_max_principle.2.2.2
            K J p0 B.k1 hk1_ge2 hJcont hJpos hJpert
        -- Step 3 (Section 5.1): eliminate every r_max ≥ 2
        have hr1 : B.rMax = 1 := by
          by_contra hr1_ne
          have hr_ge2 : 2 ≤ B.rMax := by
            have := B.rMax_pos
            omega
          obtain ⟨a, C, ha, h0, h1, hbdd2⟩ := B.diagRGe2Data hQ hk1 hr_ge2
          obtain ⟨hC1, hC2, hr2⟩ :=
            section_5_1_divided_difference_and_rmax2_blowup.2.2.1 B.rMax a C hr_ge2 ha h0 h1
          have hC_lt_neg1 : C < -1 := by
            rw [hr2] at hC2
            norm_num at hC2
            exact hC2
          obtain ⟨Mbound, hMbound⟩ := hbdd2 hr2
          obtain ⟨ρ₁, ρ₂, h1', h12', h2', hgt⟩ :=
            section_5_1_divided_difference_and_rmax2_blowup.2.2.2.2.2 a C ha hC1 hC_lt_neg1 Mbound
          exact not_lt_of_ge (hMbound ρ₁ ρ₂ h1' h12' h2') hgt
        -- Step 4 (Section 5.2 + Matveev-Mounoud 2010): volume lock C = -1 ⇒ Gallot-Tanno contradiction
        obtain ⟨C, Vol, B0, hVol, hvolEq, hGT⟩ := B.diagR1Data hQ hk1 hr1
        have hC_eq : C = -1 :=
          section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno.2.1
            (M.dim - 1) C Vol (by omega) hVol hvolEq
        obtain ⟨hB0, hsol⟩ := hGT hC_eq
        exact L.matveev_mounoud_2010_gallot_tanno M B0 hind hdim3 hB0 hsol

/-- Proof of Corollary 1.3 (identity components `Proj₀ = Aff₀`, general closed manifolds,
and cocompact isometric covers). -/
theorem corollary_1_3_groups : corollary_1_3_groups_stmt := by
  constructor
  · intro L M C hind hbridge
    have hall : ∀ v, M.IsProjective v → M.IsAffine v :=
      theorem_1_1_main L M hind hbridge
    exact ⟨C.kobayashi_lie_alg_to_group hall,
      fun v hv => C.pullback_affine v (hall (C.descend v) (C.descend_proj v hv))⟩
  · intro L M hdim hcases hbridge v hv
    rcases hcases with hind | ⟨hdef, hnot⟩
    · exact theorem_1_1_main L M hind
        (fun w hw hna hd3 hd2 => hbridge w hw hna hind hd3 hd2) v hv
    · exact L.matveev_2007_definite M hdim hdef hnot v hv

end ProjectiveLO.Proofs

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ProjectiveLO.Paper.Statements
import ProjectiveLO.Proofs.GlobalClosure
import ProjectiveLO.Proofs.Heisenberg
import ProjectiveLO.Proofs.NoncompactModel
import ProjectiveLO.Proofs.Section2and3
import ProjectiveLO.Proofs.Section4andProp14
import ProjectiveLO.Proofs.Section5
import ProjectiveLO.Proofs.VSIBlock

/-!
# Proved Paper Theorems

Re-exports all 14 proved theorems matching the frozen statements in
`ProjectiveLO.Paper.Statements`:
- **Part I** (100% unconditional geometric sharpness & all-orders VSI obstruction):
  `theorem_1_2_sharpness`, `proposition_1_5_noncompact`,
  `proposition_6_1_vsi_all_orders`, `proposition_6_1_smooth_base`,
  `proposition_6_1_nabla_lambda`, `proposition_6_1_k4_weyl`.
- **Part II** (100% unconditional core engines of Sections 2–5 & Proposition 1.4):
  `lemma_2_1_canonical_reduction`, `lemma_3_1_spectral_riccati_and_bezout`,
  `theorem_4_2_and_4_3_single_block_max_principle`,
  `section_5_1_divided_difference_and_rmax2_blowup`,
  `section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno`,
  `proposition_1_4_lorentzian_surface_core`.
- **Part III** (Global closed-manifold closure explicitly parameterized by
  `ExternalLiterature` and `SmoothD2Bridge`):
  `theorem_1_1_main`, `corollary_1_3_groups`.
-/

public section

namespace ProjectiveLO.Paper

theorem theorem_1_2_sharpness : theorem_1_2_sharpness_stmt :=
  ProjectiveLO.Proofs.theorem_1_2_sharpness

theorem proposition_1_5_noncompact : proposition_1_5_noncompact_stmt :=
  ProjectiveLO.Proofs.proposition_1_5_noncompact

theorem proposition_6_1_vsi_all_orders : proposition_6_1_vsi_all_orders_stmt :=
  ProjectiveLO.Proofs.proposition_6_1_vsi_all_orders

theorem proposition_6_1_smooth_base : proposition_6_1_smooth_base_stmt :=
  ProjectiveLO.Proofs.proposition_6_1_smooth_base

theorem proposition_6_1_nabla_lambda : proposition_6_1_nabla_lambda_stmt :=
  ProjectiveLO.Proofs.proposition_6_1_nabla_lambda

theorem proposition_6_1_k4_weyl : proposition_6_1_k4_weyl_stmt :=
  ProjectiveLO.Proofs.proposition_6_1_k4_weyl

theorem lemma_2_1_canonical_reduction : lemma_2_1_canonical_reduction_stmt :=
  ProjectiveLO.Proofs.lemma_2_1_canonical_reduction

theorem lemma_3_1_spectral_riccati_and_bezout : lemma_3_1_spectral_riccati_and_bezout_stmt :=
  ProjectiveLO.Proofs.lemma_3_1_spectral_riccati_and_bezout

theorem theorem_4_2_and_4_3_single_block_max_principle :
    theorem_4_2_and_4_3_single_block_max_principle_stmt :=
  ProjectiveLO.Proofs.theorem_4_2_and_4_3_single_block_max_principle

theorem section_5_1_divided_difference_and_rmax2_blowup :
    section_5_1_divided_difference_and_rmax2_blowup_stmt :=
  ProjectiveLO.Proofs.section_5_1_divided_difference_and_rmax2_blowup

theorem section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno :
    section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno_stmt :=
  ProjectiveLO.Proofs.section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno

theorem proposition_1_4_lorentzian_surface_core :
    proposition_1_4_lorentzian_surface_core_stmt :=
  ProjectiveLO.Proofs.proposition_1_4_lorentzian_surface_core

theorem theorem_1_1_main : theorem_1_1_main_stmt :=
  ProjectiveLO.Proofs.theorem_1_1_main

theorem corollary_1_3_groups : corollary_1_3_groups_stmt :=
  ProjectiveLO.Proofs.corollary_1_3_groups

end ProjectiveLO.Paper

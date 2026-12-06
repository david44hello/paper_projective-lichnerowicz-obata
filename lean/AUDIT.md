# Kernel axiom audit

Lean reported dependencies for 14 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ProjectiveLO.Paper.corollary_1_3_groups` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.lemma_2_1_canonical_reduction` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.lemma_3_1_spectral_riccati_and_bezout` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.proposition_1_4_lorentzian_surface_core` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.proposition_1_5_noncompact` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.proposition_6_1_k4_weyl` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.proposition_6_1_nabla_lambda` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.proposition_6_1_smooth_base` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.proposition_6_1_vsi_all_orders` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.section_5_1_divided_difference_and_rmax2_blowup` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.theorem_1_1_main` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.theorem_1_2_sharpness` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ProjectiveLO.Paper.theorem_4_2_and_4_3_single_block_max_principle` | 10 | `Classical.choice`, `Quot.sound`, `propext` |

# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RohrlichLang.Statements.ex_5_1_gamma_triplication_identity` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.ex_5_1_level_12_obstruction` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.ex_5_2_low_level_bases` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.ex_5_3_joint_gamma_mtm_independence` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_2_1_goursat_iso` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_2_1_identity_component_reduction` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_2_1_kernel_slice_surj` | 2 | `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_2_1_reductive_unipotent_goursat` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_4_1_1_kubert_span` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_4_1_2_even_odd_distributions` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_4_1_2_rank_and_integral_freeness` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_4_1_3_gamma_upper_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_4_2_1_cyclic_curve_counts_and_beta` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.lem_4_2_2_hodge_character_sums_and_mt_dim` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.rem_3_1_pure_abelian_obstruction` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_1_abelian_mtm_linear_disjointness` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_1_directed_union_linear_disjoint` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_1_linear_disjoint_consequences` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_1_step3_orbit_squeeze` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_1_step4_pure_transc_linear_disjoint` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_2_1_binomial_ideal_generation` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_2_1_rohrlich_lang_main` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_2_1_square_root_saturation` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RohrlichLang.Statements.thm_1_2_2_gamma_mtm_linear_disjointness` | 24 | `Classical.choice`, `Quot.sound`, `propext` |

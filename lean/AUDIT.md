# Kernel axiom audit

Lean reported dependencies for 55 distinct declarations in 56 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BresinskyB.Paper.bettiFinset_iff_isBetti_and_finite` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.corollary_2_3_nowrap_x` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.delta_not_mem_and_foursums` | 5 | `Quot.sound`, `propext` |
| `BresinskyB.Paper.herzog_three_gen` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_2_1_edge_collapse` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_2_5_axis_uncond` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_3_1_orbits13` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_4_1_walklock` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_4_2_opp3` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_4_3_gaplock` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_4_4_gaplock_dn` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_5_1_o12_line` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_6_1_6axis` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_6_3_bot_compare` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_7_1_aa_setup` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_7_3_aa_uxkill_eta0` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_7_4_aa_xjump_g2` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_7_5_aa_g0_g4` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.lemma_7_6_boundary_sat` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.maximal_walks_finite` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.pair_quad_boundary_le_six` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.pair_quad_sig_forbidden` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_2_4_z3dual` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_3_2_unified6` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_3_3_rem3` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_3_4_nonmatched_budget` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_4_5_twopair_budget` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_4_6_c6_minmult` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_6_2_c_kill` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_6_4_ba_sharp` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_6_5_bb_sharp` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.proposition_7_2_aa_interior` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.rosales_presentation_formula` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.sec2_pair_unwrapped_unique_and_sylvester` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.sec4_pq_dual_identities` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.sec5_b123_unique_reps` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.sec6_type_b_forces_boundary` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.sec6_walk_shift_and_endpoints` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.sec7_aa_walk_data_exists` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.special_foursums_budget` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.table1_three_pair_rho_le_six` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_1_1_main` | 13, 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_1_1_part1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_1_1_part2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_1_1_part3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_2_2_nowrap` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_4_7_c6_sharp` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_5_2_o12_sharp` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.theorem_7_7_aa_sharp` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.witness_5_2_m3_eq_0` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.witness_5_2_m3_eq_3` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.witness_6_4_ab_len_3` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.witness_6_4_ba_len_3` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.witness_6_5_bb_len_2` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BresinskyB.Paper.witness_7_7_aa_len_3_rho_22` | 58 | `Classical.choice`, `Quot.sound`, `propext` |

# Kernel axiom audit

Lean reported dependencies for 34 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 19.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PlanarDistinctDistances.cor_5_7` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.cor_5_7_full` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.ex_7_5_a` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.ex_7_5_b` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.ex_7_5_c` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.ex_7_5_field` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.ex_7_5_pieces` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.ex_7_5_rotation` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_4_8_finite` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_4_8_norm` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_4_9_count` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_4_9_line` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_4_9_line_one` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_5_3` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.lem_5_4` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.prop_4_7_of_props` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.rem_6_2` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.rem_7_6` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_4_10_collinear` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_4_10_of_prop_4_7` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_4_10_of_props` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_4_10_parts23` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_4_10_rich_lines` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_2_field` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_2_field_of_thmA1` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_2_height` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_6` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_6_proj` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_6_tail` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_8` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_5_8_full` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_6_1_full` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_7_1_card_lower` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlanarDistinctDistances.thm_7_1_card_upper` | 42 | `Classical.choice`, `Quot.sound`, `propext` |

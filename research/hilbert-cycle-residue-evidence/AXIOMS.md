# Hilbert fixed-seven Lean axiom audit

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

GitHub Codespaces rechecked the exact [Lean source](hilbert-density-arithmetic.lean) from [LemmaPilot PR #14](https://github.com/ilakkmanoharan/LemmaPilot/pull/14) at commit `a8c389ed97a2b02fe78a71591c1b6931737e463c`. Lean 4.33.1 exited successfully. This audit reports all 33 requested declarations. It contains only standard Lean kernel dependencies and no `sorryAx`. No new axiom was proposed.

- Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`
- Lean file SHA-256 `e066e36af34819eeb6209011aa101bd1236a96e2668611cb03cf6b8f0e40d956`

## Printed dependencies

```text
'hilbert_six_growth_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_survival_density_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_small_starts_divisible_after_shift' depends on axioms: [propext]
'hilbert_cycle_power_comparisons' depends on axioms: [propext]
'hilbert_cycle_length_from_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_residue_class_spacing' depends on axioms: [propext, Quot.sound]
'hilbert_binary_exit_lifts_distinct' depends on axioms: [propext, Quot.sound]
'hilbert_larger_child_exceeds_modulus' depends on axioms: [propext, Quot.sound]
'hilbert_lift_positive_seed_obstruction' depends on axioms: [propext, Quot.sound]
'hilbert_seven_step_growth_constants' depends on axioms: [propext]
'hilbert_distinct_tags_block_aligned_match' depends on axioms: [propext, Quot.sound]
'hilbert_seven_prefix_offset' depends on axioms: [propext, Quot.sound]
'hilbert_seven_inverse' depends on axioms: [propext]
'hilbert_seven_offset_certificate' depends on axioms: [propext]
'hilbert_seven_consecutive_prefix_lower_bound' depends on axioms: [propext, Quot.sound]
'hilbert_seven_complexity_power_gap' depends on axioms: [propext]
'hilbert_seven_offset_tracks_residue' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_floor_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_restricted_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_original_seed_lower_bound' depends on axioms: [propext, Quot.sound]
'hilbert_seven_filter_zero_propagates' depends on axioms: [propext, Quot.sound]
'hilbert_seven_filter_constants' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_four_seed_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_four_seed_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_translated_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_pair_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_pair_subset_constant' depends on axioms: [propext]
'hilbert_seven_constant_digit_forces_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_midpoint_step' depends on axioms: [propext, Quot.sound]
'hilbert_seven_three_shift_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'hilbert_seven_affine_digit_relation' depends on axioms: [propext, Quot.sound]
'hilbert_seven_affine_slope' depends on axioms: [propext, Quot.sound]
'hilbert_seven_affine_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# Lean axiom audit

Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)

GitHub Codespaces rechecked all 15 theorem declarations from the four exact PR #8 modules and three declarations in the separate signed-error file. The source copy is unchanged. Temporary verification copies appended `#print axioms` for every theorem. For the expanding-block module, use `lake env lean FILE` in the pinned Formal Conjectures Mathlib environment. For the other modules, use `lean FILE` with Lean 4.33.1. Each line below is kernel output. No new axiom is proposed.

```text
'TernaryExactStopping.exact_stopping_in_each_class' depends on axioms: [propext, Quot.sound]
'TernaryExactStopping.zero_run' depends on axioms: [propext]
'TernaryExactStopping.four_power_mod_three' depends on axioms: [propext]
'TernaryExactStopping.three_power_mod_seven_ne_zero' depends on axioms: [propext, Quot.sound]
'TernaryExactStopping.class_witness' depends on axioms: [propext, Quot.sound]
'TernaryExpandingBlocks.repeated_block_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryExpandingBlocks.growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryExpandingBlocks.repeated_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryFractionalWindows.one_step_nesting' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryFractionalWindows.paired_step_nesting' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryFractionalWindows.two_tests_do_not_force_the_step' does not depend on any axioms
'TernaryPairedCeiling.residue_flips' depends on axioms: [propext, Quot.sound]
'TernaryPairedCeiling.paired_ceiling' depends on axioms: [propext, Quot.sound]
'TernaryPairedCeiling.multiple_of_seven' depends on axioms: [propext, Quot.sound]
'TernaryPairedCeiling.paired_recurrence' depends on axioms: [propext, Quot.sound]
'TernarySignedErrors.nearest_integer_update' depends on axioms: [propext, Quot.sound]
'TernarySignedErrors.signed_error_identity' depends on axioms: [propext, Quot.sound]
'TernarySignedErrors.signed_error_sum' depends on axioms: [propext, Quot.sound]
```

## Lean source SHA-256

```text
0b99656dbfeff4bb74f758f1a03b4543fa54d8d75d50cae53650abebc521a00d  pr8/TernaryExactStopping.lean
c8de042635e788c21d2eab9b1488817720f32d93ac56d6e347f70817e430960b  pr8/TernaryExpandingBlocks.lean
83ff8d15f3d1a2fcc4638094edb338f6ab8cf527be62fd4fb10bc076984dd8fa  pr8/TernaryFractionalWindows.lean
af1db9d762456dfb7c7ee78f4c983a9f39e381f842922966b75b678cf3106914  pr8/TernaryPairedCeiling.lean
5643ab859a5c20330f35b9c66acc0cb4951004cf8b8c6b6425f56f4b9016c648  TernarySignedErrors.lean
```

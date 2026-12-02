import OMAStatements.S_oeis_a213687
import Mathlib

open OMA.S_oeis_a213687

theorem OMA.solution : type_of% @OMA.S_oeis_a213687.main := by
  intro k t
  constructor
  · unfold esValue
    omega
  · have hpos : 0 < esValue k t := by
      unfold esValue
      omega
    have hp : ((esValue k t : ℚ)) ≠ 0 := by
      exact_mod_cast (ne_of_gt hpos)
    have hk : ((1 + k : ℚ)) ≠ 0 := by positivity
    have ht : ((2 * t + 1 : ℚ)) ≠ 0 := by positivity
    field_simp [hp, hk, ht]
    unfold esValue
    push_cast
    ring

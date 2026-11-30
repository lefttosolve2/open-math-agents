import OMAStatements.S_mo_78626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78626.main := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro p hp hpr
    interval_cases p <;> first
      | (exfalso; revert hpr; decide)
      | decide
  · decide

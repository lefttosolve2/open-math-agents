import OMAStatements.S_mo_357378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357378.main := by
  refine ⟨fun a y _ => ?_, by decide⟩
  constructor
  · intro h
    have h' : ((y : ℚ)) ^ 2 = (a : ℚ) ^ 3 + 3 * a := by exact_mod_cast h
    linear_combination (-1/4 : ℚ) * h'
  · intro h
    have h' : ((y : ℚ)) ^ 2 = (a : ℚ) ^ 3 + 3 * a := by linear_combination (-4 : ℚ) * h
    exact_mod_cast h'

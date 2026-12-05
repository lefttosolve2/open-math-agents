import OMAStatements.S_mo_227986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227986.main := fun C => ⟨|C| + 1, by positivity, by
  rw [div_lt_one (by positivity)]
  linarith [le_abs_self C]⟩

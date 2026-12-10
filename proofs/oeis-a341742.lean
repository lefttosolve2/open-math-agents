import OMAStatements.S_oeis_a341742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a341742.main := by
  intro h _
  exfalso
  have := h 2 (by norm_num) 2 3 (by norm_num)
  apply this
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  decide

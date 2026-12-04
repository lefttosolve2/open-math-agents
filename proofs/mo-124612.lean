import OMAStatements.S_mo_124612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  constructor
  · rw [mul_comm (-b) (Real.exp _)]
    exact (Real.hasDerivAt_exp (-b * t)).comp t (hasDerivAt_const_mul (-b))
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp

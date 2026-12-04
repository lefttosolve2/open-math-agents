import OMAStatements.S_mo_124612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (-b)).exp
    exact h.congr_deriv (by ring)
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp

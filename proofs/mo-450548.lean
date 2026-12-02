import OMAStatements.S_mo_450548
import Mathlib

open OMA.S_mo_450548

theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r hr hr1
  refine ⟨Real.exp_zero, fun t => Real.hasDerivAt_exp t, ?_⟩
  intro t ht
  rw [abs_of_pos (Real.exp_pos t)]
  have h := Real.add_one_le_exp t
  linarith
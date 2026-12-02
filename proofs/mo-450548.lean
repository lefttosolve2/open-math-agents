import OMAStatements.S_mo_450548
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r h0 h1
  refine ⟨Real.exp_zero, Real.hasDerivAt_exp, ?_⟩
  intro t ht
  rw [abs_of_pos (Real.exp_pos t)]
  linarith [Real.one_le_exp ht]

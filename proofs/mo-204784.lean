import OMAStatements.S_mo_204784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro a b z
  refine ⟨by linarith [Complex.normSq_nonneg (a - z)], ?_⟩
  rw [add_eq_right, Complex.normSq_eq_zero, sub_eq_zero, eq_comm]

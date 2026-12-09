import OMAStatements.S_mo_71234
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_71234.main := by
  intro a x
  simp [Finset.sum_range_succ, Nat.choose]
  ring

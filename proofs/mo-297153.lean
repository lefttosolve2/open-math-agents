import OMAStatements.S_mo_297153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by

  intro β n
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, pow_succ, mul_comm]

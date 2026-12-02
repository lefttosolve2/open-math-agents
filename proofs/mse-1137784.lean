import OMAStatements.S_mse_1137784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1137784.main := by
  intro x y z h
  have h4 : (y ^ 2 + z ^ 2 + 1) % 4 = 0 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hy with hy | hy | hy | hy <;> rcases hz with hz | hz | hz | hz <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hy, hz] at h4

import OMAStatements.S_mse_1593273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1593273.main := by
  intro a ha
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  exact ⟨(2 * j + 1) * (j + 1), by linear_combination 16 * (k * (k + 1) + 2 * j + 3) * hj⟩

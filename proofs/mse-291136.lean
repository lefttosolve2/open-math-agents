import OMAStatements.S_mse_291136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_291136.main := by
  intro a
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    exact ⟨k ^ 2, by ring⟩
  · rw [show (2 * k + 1) ^ 2 = 1 + (2 * k ^ 2 + 2 * k) * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero]
    rw [show (1 : ℤ) / 2 = 0 by norm_num, zero_add]
    exact ⟨k ^ 2 + k, by ring⟩

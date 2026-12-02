import OMAStatements.S_mse_388532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_388532.main := by
  intro n
  have h := add_pow (1 : ℕ) 2 n
  rw [show (1 : ℕ) + 2 = 3 by norm_num] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

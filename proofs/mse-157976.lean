import OMAStatements.S_mse_157976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_157976.main := by
  have h : ∑' i : ℕ, (1 / 10 : ℝ) ^ (i + 1) = 1 / 9 := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [tsum_mul_left, h]
  norm_num

import OMAStatements.S_mse_3240133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3240133.main := by
  intro n M hM hU
  have hd : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hU).ne_zero
  have h := congrArg Matrix.det hM
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h
  have h1 : ((-1 : ℝ) ^ n - 1) * M.det = 0 := by
    linear_combination (-1 : ℝ) * h
  have h2 : (-1 : ℝ) ^ n = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd)
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h2

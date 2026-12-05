import OMAStatements.S_mse_827671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_827671.main := by
  intro n A B hA hB h
  have h1 : A * B = -(B * A) := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin] at h2
  have hAB : A.det * B.det ≠ 0 := mul_ne_zero hA.ne_zero hB.ne_zero
  have h4 : (1 - (-1 : ℝ) ^ n) * (A.det * B.det) = 0 := by linear_combination h2
  have h5 := (mul_eq_zero.mp h4).resolve_right hAB
  have h3 : (-1 : ℝ) ^ n = 1 := by linarith
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h3

import OMAStatements.S_mse_2963019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2963019.main := by
  intro A B hB h
  have h1 : B * (A * B).transpose = -A := by
    have e : (A * B).transpose = -(B⁻¹ * A) := eq_neg_of_add_eq_zero_left h
    rw [e, mul_neg, ← mul_assoc, Matrix.mul_nonsing_inv B hB, one_mul]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin] at h2
  have h3 : A.det * (B.det ^ 2 + 1) = 0 := by linear_combination h2
  have h4 : B.det ^ 2 + 1 ≠ 0 := by positivity
  exact (mul_eq_zero.mp h3).resolve_right h4

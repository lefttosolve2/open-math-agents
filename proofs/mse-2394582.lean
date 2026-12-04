import OMAStatements.S_mse_2394582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2394582.main := by
  intro x
  have hs : √(x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have e : -x + √((-x) ^ 2 + 1) = (x + √(x ^ 2 + 1))⁻¹ := by
    rw [neg_sq]
    apply eq_inv_of_mul_eq_one_left
    linear_combination hs
  rw [e, Real.log_inv]

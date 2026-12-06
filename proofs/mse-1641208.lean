import OMAStatements.S_mse_1641208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1641208.main := by
  intro R _ a b hne h3 h2 hu
  have key : (a ^ 2 + b ^ 2) * (a - b) = 0 := by
    have e : (a ^ 2 + b ^ 2) * (a - b) = a ^ 3 - a ^ 2 * b + b ^ 2 * a - b ^ 3 := by noncomm_ring
    rw [e, h2, h3]
    abel
  exact hne (sub_eq_zero.mp (hu.mul_right_eq_zero.mp key))

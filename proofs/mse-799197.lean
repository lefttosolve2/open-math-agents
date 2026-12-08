import OMAStatements.S_mse_799197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_799197.main := by
  intro R _
  constructor
  · intro h a b
    have h1 := h a b
    rw [add_mul, mul_sub, mul_sub, sq, sq] at h1
    have h2 : a * a - a * b + (b * a - b * b) - (a * a - b * b) = 0 := sub_eq_zero.mpr h1
    have h3 : a * a - a * b + (b * a - b * b) - (a * a - b * b) = b * a - a * b := by abel
    rw [h3] at h2
    exact (sub_eq_zero.mp h2).symm
  · intro h a b
    rw [add_mul, mul_sub, mul_sub, h b a, sq, sq]
    abel

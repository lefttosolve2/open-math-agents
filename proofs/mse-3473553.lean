import OMAStatements.S_mse_3473553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3473553.main := by
  intro x θ hx h
  have e2 : x ^ 2 + 1 / x ^ 2 = (x + 1 / x) ^ 2 - 2 := by
    field_simp
    ring
  have e3 : x ^ 3 + 1 / x ^ 3 = (x + 1 / x) ^ 3 - 3 * (x + 1 / x) := by
    field_simp
    ring
  rw [e2, e3, h, Real.cos_two_mul, Real.cos_three_mul]
  push_cast
  constructor <;> ring

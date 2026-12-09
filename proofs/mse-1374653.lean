import OMAStatements.S_mse_1374653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1374653.main := by
  intro x y hx h
  have hd : x ^ 2 + 2 ≠ 0 := by positivity
  rw [eq_div_iff hd] at h
  have h2 : x ^ 2 * (y - 3) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (pow_ne_zero 2 hx)
  · linarith

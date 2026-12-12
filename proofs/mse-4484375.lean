import OMAStatements.S_mse_4484375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4484375.main := by
  intro f h x
  have h0 : f 0 = 0 := by
    have := h 0 0
    rw [mul_zero, zero_mul, add_zero] at this
    exact this
  have h1 := h x 0
  rw [mul_zero, h0, zero_mul, add_zero] at h1
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, h0]
  · rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact absurd h2 hx
    · exact h2

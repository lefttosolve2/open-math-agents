import OMAStatements.S_mse_1835452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1835452.main := by
  intro x h
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx3 : 0 < x + 3 := by linarith
  rw [abs_of_pos hx3, div_lt_iff₀ hx3]
  have e : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x + 1)]
  nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < x + 1)]

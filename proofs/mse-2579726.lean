import OMAStatements.S_mse_2579726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2579726.main := by
  intro i g c n hc h1 h2
  constructor
  · intro h
    have hm : (n - 40) * c = 0 := by
      linear_combination (-(1 : ℝ) / 8) * h + (1 / 8 : ℝ) * h1 - (22 / 48 : ℝ) * (h1 - h2)
    rcases mul_eq_zero.mp hm with h0 | h0
    · linarith
    · linarith
  · intro hn
    subst hn
    linear_combination h1 - (22 / 6 : ℝ) * (h1 - h2)

import OMAStatements.S_mse_1140149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1140149.main := by
  intro F _ a b c h
  by_cases hc : c ^ 2 + 1 = 0
  · exact ⟨c, 0, by linear_combination hc⟩
  · refine ⟨(a * c - b) / (c ^ 2 + 1), (a + b * c) / (c ^ 2 + 1), ?_⟩
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hc)]
    linear_combination (c ^ 2 + 1) * h

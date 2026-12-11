import OMAStatements.S_mse_396248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_396248.main := by
  intro ω h3 hω
  have h1 : 1 + ω + ω ^ 2 = 0 := by
    have h0 : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hω)
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (1 + ω) * h3 + 2 * h1
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination 2 * h3 + 2 * h1
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination 2 * h3 + 2 * h1

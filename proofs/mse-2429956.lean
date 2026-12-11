import OMAStatements.S_mse_2429956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2429956.main := by
  intro R _ ι φ
  have h : (φ (ι Complex.I)) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
  nlinarith [sq_nonneg (φ (ι Complex.I))]

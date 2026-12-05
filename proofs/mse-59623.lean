import OMAStatements.S_mse_59623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_59623.main := by
  intro x
  have h := Real.sin_sub x (x - 1)
  rw [show x - (x - 1) = 1 by ring] at h
  have h1 : Real.sin x * Real.cos (x - 1) ≤ |Real.sin x| := by
    calc Real.sin x * Real.cos (x - 1) ≤ |Real.sin x * Real.cos (x - 1)| := le_abs_self _
      _ = |Real.sin x| * |Real.cos (x - 1)| := abs_mul _ _
      _ ≤ |Real.sin x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.sin x| := mul_one _
  have h2 : -(Real.cos x * Real.sin (x - 1)) ≤ |Real.sin (x - 1)| := by
    calc -(Real.cos x * Real.sin (x - 1)) ≤ |Real.cos x * Real.sin (x - 1)| := neg_le_abs _
      _ = |Real.cos x| * |Real.sin (x - 1)| := abs_mul _ _
      _ ≤ 1 * |Real.sin (x - 1)| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.sin (x - 1)| := one_mul _
  linarith

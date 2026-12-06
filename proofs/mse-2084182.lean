import OMAStatements.S_mse_2084182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2084182.main := by
  intro A B C y h1 h2
  have sA := Real.sin_sq_add_cos_sq A
  have sB := Real.sin_sq_add_cos_sq B
  have sC := Real.sin_sq_add_cos_sq C
  have hy : y * y = (Real.sin A * Real.sin B * Real.sin C) ^ 2 := by
    calc y * y = ((1 + Real.cos A) * (1 + Real.cos B) * (1 + Real.cos C)) *
          ((1 - Real.cos A) * (1 - Real.cos B) * (1 - Real.cos C)) := by rw [← h1, ← h2]
      _ = (1 - Real.cos A ^ 2) * (1 - Real.cos B ^ 2) * (1 - Real.cos C ^ 2) := by ring
      _ = (Real.sin A * Real.sin B * Real.sin C) ^ 2 := by
        rw [show 1 - Real.cos A ^ 2 = Real.sin A ^ 2 by linarith,
          show 1 - Real.cos B ^ 2 = Real.sin B ^ 2 by linarith,
          show 1 - Real.cos C ^ 2 = Real.sin C ^ 2 by linarith]
        ring
  have hprod : (y - Real.sin A * Real.sin B * Real.sin C) * (y + Real.sin A * Real.sin B * Real.sin C) = 0 := by
    linear_combination hy
  rcases mul_eq_zero.mp hprod with h | h
  · left
    linarith
  · right
    linarith

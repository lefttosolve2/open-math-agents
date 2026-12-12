import OMAStatements.S_mse_1918684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1918684.main := by
  intro x y hx
  have ha : 0 < x ^ y := Real.rpow_pos_of_pos hx y
  rw [Real.rpow_neg hx.le]
  generalize x ^ y = a at ha ⊢
  have h : 2 * a ≤ a * a + 1 := by nlinarith [sq_nonneg (a - 1)]
  rw [← sub_nonneg]
  have e : a + a⁻¹ - 2 = (a - 1) ^ 2 / a := by field_simp; ring
  rw [e]
  positivity

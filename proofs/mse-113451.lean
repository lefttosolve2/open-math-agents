import OMAStatements.S_mse_113451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_113451.main := by
  intro x hx
  have s1 : Real.sin x = Real.sin (3 * x) * Real.cos (2 * x) - Real.cos (3 * x) * Real.sin (2 * x) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have s5 : Real.sin (5 * x) = Real.sin (3 * x) * Real.cos (2 * x) + Real.cos (3 * x) * Real.sin (2 * x) := by
    rw [← Real.sin_add]
    congr 1
    ring
  have c1 : Real.cos x = Real.cos (3 * x) * Real.cos (2 * x) + Real.sin (3 * x) * Real.sin (2 * x) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have c5 : Real.cos (5 * x) = Real.cos (3 * x) * Real.cos (2 * x) - Real.sin (3 * x) * Real.sin (2 * x) := by
    rw [← Real.cos_add]
    congr 1
    ring
  have hD : Real.cos x + Real.cos (3 * x) + Real.cos (5 * x) = Real.cos (3 * x) * (1 + 2 * Real.cos (2 * x)) := by
    rw [c1, c5]
    ring
  have hN : Real.sin x + Real.sin (3 * x) + Real.sin (5 * x) = Real.sin (3 * x) * (1 + 2 * Real.cos (2 * x)) := by
    rw [s1, s5]
    ring
  have hk : 1 + 2 * Real.cos (2 * x) ≠ 0 := by
    intro h
    apply hx
    rw [hD, h, mul_zero]
  rw [Real.tan_eq_sin_div_cos, hN, hD, mul_div_mul_right _ _ hk]

import OMAStatements.S_mse_880899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_880899.main := by
  intro x hs hc
  have key : ∀ s c : ℝ, s ≠ 0 → c ≠ 0 →
      (1 / s - 1 / c) * (c / s - s / c) - (1 / s + 1 / c) * (1 / c * (1 / s) - 2)
        = (c + s) / (s ^ 2 * c ^ 2) * (s ^ 2 + c ^ 2 - 1) := by
    intro s c hs hc
    field_simp
    ring
  rw [← sub_eq_zero, key _ _ hs hc, Real.sin_sq_add_cos_sq, sub_self, mul_zero]

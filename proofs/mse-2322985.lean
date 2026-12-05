import OMAStatements.S_mse_2322985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2322985.main := by
  intro G _ h a b
  have h1 : ∀ x : G, x * x * (x * x) = 1 := by
    intro x
    have e := h x x
    calc x * x * (x * x) = (x⁻¹ * x⁻¹) * (x * x) := by rw [← e]
      _ = 1 := by group
  have h2 : ∀ x : G, x = x⁻¹ := by
    intro x
    have e := h x (x * x)
    have hinv : (x * x)⁻¹ = x * x := inv_eq_of_mul_eq_one_right (h1 x)
    rw [hinv] at e
    exact mul_right_cancel e
  calc a * b = (a * b)⁻¹ := h2 (a * b)
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [← h2 a, ← h2 b]

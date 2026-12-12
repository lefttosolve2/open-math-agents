import Mathlib

/-!
# eˣ and e⁻ˣ are linearly independent

The question: show that `eˣ` and `e⁻ˣ` are linearly independent in `C(−∞, ∞)`. Stated as: if `a eˣ + b e⁻ˣ = 0` for all real `x`, then `a = b = 0`. At `x = 0`, `a + b = 0`; at `x = 1`, `a(e − e⁻¹) = 0` with `e − e⁻¹ > 0`.

Source: https://math.stackexchange.com/questions/2102122
-/

namespace OMA.S_mse_2102122

theorem main : ∀ a b : ℝ, (∀ x : ℝ, a * Real.exp x + b * Real.exp (-x) = 0) → a = 0 ∧ b = 0 := by
  sorry

end OMA.S_mse_2102122

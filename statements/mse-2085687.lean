import Mathlib

/-!
# a cos x + b sin x = √(a² + b²) cos(x − α) for a suitable α

The question: show `a cos x + b sin x = √(a² + b²) cos(x − α)` and find the phase `α`, and check a right-triangle proof. Stated for all real `a, b`: some `α` works for every `x`. For `(a, b) ≠ (0, 0)` take `α = arg(a + bi)`, so `cos α = a/√(a² + b²)` and `sin α = b/√(a² + b²)`, and expand `cos(x − α)`; for `a = b = 0` any `α` works.

Source: https://math.stackexchange.com/questions/2085687
-/

namespace OMA.S_mse_2085687

theorem main : ∀ a b : ℝ, ∃ α : ℝ, ∀ x : ℝ, a * Real.cos x + b * Real.sin x = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (x - α) := by
  sorry

end OMA.S_mse_2085687

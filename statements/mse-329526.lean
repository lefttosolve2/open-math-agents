import Mathlib

/-!
# cos²x − sin²x = 1 exactly when x is an integer multiple of π

The question: solve `cos²x − sin²x = 1` for real `x`. Stated: the solutions are exactly `x = kπ` with `k ∈ ℤ`. The left side is `cos 2x`, and `cos 2x = 1` exactly when `2x ∈ 2πℤ`.

Source: https://math.stackexchange.com/questions/329526
-/

namespace OMA.S_mse_329526

theorem main : ∀ x : ℝ, Real.cos x ^ 2 - Real.sin x ^ 2 = 1 ↔ ∃ k : ℤ, x = k * Real.pi := by
  sorry

end OMA.S_mse_329526

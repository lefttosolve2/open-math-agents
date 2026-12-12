import Mathlib

/-!
# An interval of width greater than one contains an integer

The question asks: to show that `(a, b)` with `b - a > 1` contains an integer.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1239124
-/

namespace OMA.S_mse_1239124

theorem main : ∀ a b : ℝ, b - a > 1 → ∃ n : ℤ, a < n ∧ (n : ℝ) < b := by
  sorry

end OMA.S_mse_1239124

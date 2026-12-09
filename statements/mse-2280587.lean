import Mathlib

/-!
# For positive integers, a/b < (1 + √5)/2 iff a² − ab − b² < 0

The question: for positive integers `a, b`, show `a/b < (1 + √5)/2` if and only if `a² − ab − b² < 0`. Both directions hold: with `s = √5`, `a/b < (1 + s)/2` means `2a − b < bs`, and since `2a − b > −b > −bs`, this is `(2a − b)² < 5b²`, i.e. `a² − ab − b² < 0`. The quadratic is read in `ℤ`.

Source: https://math.stackexchange.com/questions/2280587
-/

namespace OMA.S_mse_2280587

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → ((a : ℝ) / b < (1 + Real.sqrt 5) / 2 ↔ (a : ℤ) ^ 2 - a * b - b ^ 2 < 0) := by
  sorry

end OMA.S_mse_2280587

import Mathlib

/-!
# If a, b, c > 0 are in harmonic progression then (a + b)/(2a − b) + (c + b)/(2c − b) ≥ 4

The question asks: if `a`, `b`, `c` are positive real numbers in harmonic progression, show that `(a + b)/(2a − b) + (c + b)/(2c − b) ≥ 4`.
Formalized here with the harmonic progression written as `2/b = 1/a + 1/c`.

Source: https://math.stackexchange.com/questions/1844773
-/

namespace OMA.S_mse_1844773

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 2 / b = 1 / a + 1 / c → (a + b) / (2 * a - b) + (c + b) / (2 * c - b) ≥ 4 := by
  sorry

end OMA.S_mse_1844773

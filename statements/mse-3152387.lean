import Mathlib

/-!
# (a+b+c)/(b-a) > 3 when ab < b^2 < 4ca

The question asks: for positive `a, b, c` with `ab < b^2 < 4ca`, prove `(a+b+c)/(b-a) > 3`.
Formalized here for real `a, b, c > 0`.

Source: https://math.stackexchange.com/questions/3152387
-/

namespace OMA.S_mse_3152387

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b < b ^ 2 → b ^ 2 < 4 * c * a → 3 < (a + b + c) / (b - a) := by
  sorry

end OMA.S_mse_3152387

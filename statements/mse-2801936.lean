import Mathlib

/-!
# x² + 8y² does not properly represent 3

The question asks how to prove that the binary quadratic form `x² + 8y²` does not properly represent `3`.
Formalized here as: there are no integers `x`, `y` with `gcd(x, y) = 1` and `x² + 8y² = 3`.

Source: https://math.stackexchange.com/questions/2801936
-/

namespace OMA.S_mse_2801936

theorem main : ¬ ∃ x y : ℤ, Int.gcd x y = 1 ∧ x ^ 2 + 8 * y ^ 2 = 3 := by
  sorry

end OMA.S_mse_2801936

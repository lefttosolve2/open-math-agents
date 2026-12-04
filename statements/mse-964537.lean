import Mathlib

/-!
# If gcd(a, b) = 1 then gcd(4a + b, a + 2b) is 1 or 7

The question asks: for integers `a, b` with `gcd(a, b) = 1`, prove that `gcd(4a + b, a + 2b)` is `1` or `7`.
The coprimality hypothesis is the one stated in the question.

Source: https://math.stackexchange.com/questions/964537
-/

namespace OMA.S_mse_964537

theorem main : ∀ a b : ℤ, IsCoprime a b → Int.gcd (4 * a + b) (a + 2 * b) = 1 ∨ Int.gcd (4 * a + b) (a + 2 * b) = 7 := by
  sorry

end OMA.S_mse_964537

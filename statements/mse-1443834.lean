import Mathlib

/-!
# Coprime a, b with ab a square: a is a square or minus a square

If `ab = y^2` and `gcd(a, b) = 1` for integers `a`, `b`, then `a` is a square or the negative of a
square.

Source: https://math.stackexchange.com/questions/1443834
-/

namespace OMA.S_mse_1443834

theorem main : ∀ a b y : ℤ, Int.gcd a b = 1 → a * b = y ^ 2 → ∃ a0 : ℤ, a = a0 ^ 2 ∨ a = -a0 ^ 2 := by
  sorry

end OMA.S_mse_1443834

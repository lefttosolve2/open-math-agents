import Mathlib

/-!
# x^3 + y^3 + z^3 - 3xyz is closed under multiplication

The question asks to prove that if `a` and `b` have the form `x³ + y³ + z³ - 3xyz` with integers `x y z`, so does `a b`.
Formalized here: for integers `a b`, if each is of that form then so is `a * b`.

Source: https://math.stackexchange.com/questions/858000
-/

namespace OMA.S_mse_858000

theorem main : ∀ a b : ℤ, (∃ x y z : ℤ, a = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z) → (∃ x y z : ℤ, b = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z) → ∃ x y z : ℤ, a * b = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z := by
  sorry

end OMA.S_mse_858000

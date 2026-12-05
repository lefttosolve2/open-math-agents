import Mathlib

/-!
# If a is the AM of b, c and b is the GM of c, a, then c is the HM of a, b

The question asks for a proof that if `a` is the arithmetic mean of `b, c` and `b` is the geometric mean of `c, a`, then `c` is the harmonic mean of `a, b`.
Formalized here: for positive reals with `a = (b + c)/2` and `b² = c a`, `c = 2ab/(a + b)`.

Source: https://math.stackexchange.com/questions/904371
-/

namespace OMA.S_mse_904371

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = (b + c) / 2 → b ^ 2 = c * a → c = 2 * a * b / (a + b) := by
  sorry

end OMA.S_mse_904371

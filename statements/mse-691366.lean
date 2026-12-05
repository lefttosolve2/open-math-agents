import Mathlib

/-!
# gcd(a, b, c) = sa + tb + uc; for 91, 903, 1792 the gcd is 7 = 10·91 − 903

The question: for integers `a, b, c`, prove there are integers `s, t, u` with `gcd(a, b, c) = sa + tb + uc`; then find such integers for `a = 91, b = 903, c = 1792`. Here `gcd(a, b, c)` is `gcd(gcd(a, b), c)` (the hypothesis `(a, b, c) ≠ (0, 0, 0)` is not needed for the identity). Answer for the example: the gcd is `7`, with `s = 10, t = −1, u = 0`.

Source: https://math.stackexchange.com/questions/691366
-/

namespace OMA.S_mse_691366

theorem main : (∀ a b c : ℤ, ∃ s t u : ℤ, (Int.gcd (Int.gcd a b) c : ℤ) = s * a + t * b + u * c) ∧ Int.gcd (Int.gcd 91 903) 1792 = 7 ∧ (7 : ℤ) = 10 * 91 + (-1) * 903 + 0 * 1792 := by
  sorry

end OMA.S_mse_691366

import Mathlib

/-!
# Bézout's identity

The question asks for a proof that `gcd(a, b)` can be written as `a x + b y` for integers `x, y`.
Formalized here: for integers `a, b` there are integers `x, y` with `gcd(a, b) = a x + b y`.

Source: https://math.stackexchange.com/questions/308431
-/

namespace OMA.S_mse_308431

theorem main : ∀ a b : ℤ, ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y := by
  sorry

end OMA.S_mse_308431

import Mathlib

/-!
# The hypotenuse of a primitive Pythagorean triple is never divisible by 3

The question: prove that in a primitive Pythagorean triple the hypotenuse is never divisible by `3`. Stated for integers `a² + b² = c²` with `gcd(a, b) = 1`. If `3 ∣ c` then `a² + b² ≡ 0 (mod 3)`, and since squares are `0` or `1 (mod 3)` this forces `3 ∣ a` and `3 ∣ b`, contradicting `gcd(a, b) = 1`.

Source: https://math.stackexchange.com/questions/1046119
-/

namespace OMA.S_mse_1046119

theorem main : ∀ a b c : ℤ, a ^ 2 + b ^ 2 = c ^ 2 → Int.gcd a b = 1 → ¬ (3 ∣ c) := by
  sorry

end OMA.S_mse_1046119

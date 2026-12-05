import Mathlib

/-!
# In a primitive Pythagorean triple exactly one of x, y, z is divisible by 5

The question asks to show that if `(x, y, z)` is a primitive Pythagorean triple, then exactly one of `x`, `y`, and `z` is divisible by `5`.
Formalized here for integers with `x² + y² = z²` and `gcd(x, y) = 1` (for a Pythagorean triple this is the same as primitivity); "exactly one" is stated as: at least one is divisible by `5`, and no two are.

Source: https://math.stackexchange.com/questions/1243371
-/

namespace OMA.S_mse_1243371

theorem main : ∀ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 → Int.gcd x y = 1 → (5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z) ∧ ¬ (5 ∣ x ∧ 5 ∣ y) ∧ ¬ (5 ∣ x ∧ 5 ∣ z) ∧ ¬ (5 ∣ y ∧ 5 ∣ z) := by
  sorry

end OMA.S_mse_1243371

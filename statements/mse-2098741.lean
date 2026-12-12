import Mathlib

/-!
# Of 59170, 59012, 59121, 59149, 59130, only 59121 is not of the form x² + y⁵

The question (multiple choice): for integers `x, y`, which of `59170, 59012, 59121, 59149, 59130` cannot be written as `x² + y⁵`? The answer is `59121`. Modulo `11`, squares lie in `{0, 1, 3, 4, 5, 9}` and fifth powers in `{0, 1, 10}`, so `x² + y⁵` is never `7 (mod 11)`, while `59121 ≡ 7`; the others are `11² + 9⁵`, `162² + 8⁵`, `10² + 9⁵`, `9² + 9⁵`.

Source: https://math.stackexchange.com/questions/2098741
-/

namespace OMA.S_mse_2098741

theorem main : (¬ ∃ x y : ℤ, x ^ 2 + y ^ 5 = 59121) ∧ (∃ x y : ℤ, x ^ 2 + y ^ 5 = 59170) ∧ (∃ x y : ℤ, x ^ 2 + y ^ 5 = 59012) ∧ (∃ x y : ℤ, x ^ 2 + y ^ 5 = 59149) ∧ (∃ x y : ℤ, x ^ 2 + y ^ 5 = 59130) := by
  sorry

end OMA.S_mse_2098741

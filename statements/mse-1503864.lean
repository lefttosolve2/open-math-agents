import Mathlib

/-!
# If gcd(a, b, c) = 1 and a² + b² = c² then 12 ∣ abc

The question asks: if `gcd(a, b, c) = 1` and `a² + b² = c²`, prove `12 ∣ abc`.
Formalized here for integers, with the three-term gcd written as `gcd(gcd(a, b), c)`.

Source: https://math.stackexchange.com/questions/1503864
-/

namespace OMA.S_mse_1503864

theorem main : ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c = 1 → a ^ 2 + b ^ 2 = c ^ 2 → (12 : ℤ) ∣ a * b * c := by
  sorry

end OMA.S_mse_1503864

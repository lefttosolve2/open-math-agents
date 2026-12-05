import Mathlib

/-!
# If gcd(7, abc) = 1 and a² + b² = c² then 7 divides a² − b²

The question asks: if `gcd(7, abc) = 1` and `a² + b² = c²`, prove that `7` divides `a² − b²`.
Formalized here for integers `a`, `b`, `c`.

Source: https://math.stackexchange.com/questions/999854
-/

namespace OMA.S_mse_999854

theorem main : ∀ a b c : ℤ, Int.gcd 7 (a * b * c) = 1 → a ^ 2 + b ^ 2 = c ^ 2 → (7 : ℤ) ∣ a ^ 2 - b ^ 2 := by
  sorry

end OMA.S_mse_999854

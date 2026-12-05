import Mathlib

/-!
# If (a + 1)/b + (b + 1)/a is an integer then gcd(a, b) ≤ √(a + b)

The question asks: for positive integers `a` and `b` such that `(a + 1)/b + (b + 1)/a` is an integer, prove that `gcd(a, b) ≤ √(a + b)`.
Formalized here with the integrality condition stated over `ℚ` and the square root taken in `ℝ`.

Source: https://math.stackexchange.com/questions/3030484
-/

namespace OMA.S_mse_3030484

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → (∃ k : ℤ, ((a : ℚ) + 1) / b + ((b : ℚ) + 1) / a = k) → (Nat.gcd a b : ℝ) ≤ Real.sqrt ((a : ℝ) + b) := by
  sorry

end OMA.S_mse_3030484

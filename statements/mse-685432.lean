import Mathlib

/-!
# If (a + b)(a + c) = (b + c)² for distinct positive integers then (b − c)² > 8(b + c)

The question asks: if distinct positive integers `a, b, c` satisfy `(a + b)(a + c) = (b + c)²`, prove that `(b − c)² > 8(b + c)`.
Formalized here with `a, b, c : ℤ` positive and pairwise distinct.

Source: https://math.stackexchange.com/questions/685432
-/

namespace OMA.S_mse_685432

theorem main : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≠ b → b ≠ c → a ≠ c → (a + b) * (a + c) = (b + c) ^ 2 → (b - c) ^ 2 > 8 * (b + c) := by
  sorry

end OMA.S_mse_685432

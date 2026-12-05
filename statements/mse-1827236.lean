import Mathlib

/-!
# If a²b ∣ a³ + b³ for positive integers then a = b

The question asks: suppose that positive integers `a` and `b` satisfy `a²b ∣ a³ + b³`; prove that `a = b`.

Source: https://math.stackexchange.com/questions/1827236
-/

namespace OMA.S_mse_1827236

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → a ^ 2 * b ∣ a ^ 3 + b ^ 3 → a = b := by
  sorry

end OMA.S_mse_1827236

import Mathlib

/-!
# n divides a²⁵ − a for every positive integer a ⟺ n ∣ 2730

The question: find all positive integers `n` such that `n` divides `a²⁵ − a` for all positive integers `a`. Answer: exactly the divisors of `2730 = 2·3·5·7·13`.

Source: https://math.stackexchange.com/questions/1476597
-/

namespace OMA.S_mse_1476597

theorem main : ∀ n : ℕ, 0 < n → ((∀ a : ℤ, 0 < a → (n : ℤ) ∣ a ^ 25 - a) ↔ n ∣ 2730) := by
  sorry

end OMA.S_mse_1476597

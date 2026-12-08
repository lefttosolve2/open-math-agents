import Mathlib

/-!
# The two numbers with sum 20 and lcm 24 are 8 and 12

The question: find two numbers whose sum is `20` and whose least common multiple is `24`. Stated for natural numbers: the pairs are exactly `(8, 12)` and `(12, 8)`.

Source: https://math.stackexchange.com/questions/1143716
-/

namespace OMA.S_mse_1143716

theorem main : ∀ a b : ℕ, (a + b = 20 ∧ Nat.lcm a b = 24) ↔ ((a = 8 ∧ b = 12) ∨ (a = 12 ∧ b = 8)) := by
  sorry

end OMA.S_mse_1143716

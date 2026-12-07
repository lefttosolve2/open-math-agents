import Mathlib

/-!
# 4a³ + 2b³ = c³ has no solution in positive integers

The question: prove, by the well-ordering principle, that `4a³ + 2b³ = c³` has no solution with `a, b, c` positive integers. Infinite descent: `c`, then `b`, then `a` must be even, and halving all three gives a smaller solution `4a′³ + 2b′³ = c′³`.

Source: https://math.stackexchange.com/questions/3357752
-/

namespace OMA.S_mse_3357752

theorem main : ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 4 * a ^ 3 + 2 * b ^ 3 = c ^ 3 := by
  sorry

end OMA.S_mse_3357752

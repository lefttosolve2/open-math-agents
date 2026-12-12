import Mathlib

/-!
# Every positive integer is at least the product of its decimal digits

The question: is every natural number greater than or equal to the product of its digits? Yes. The hypothesis `n ≥ 1` is added: `Nat.digits 10 0` is the empty list, whose product is `1`. Peeling off the last digit `d`: if the rest `r` has digit product at most `r`, then `d · prod ≤ 9r ≤ d + 10r`.

Source: https://math.stackexchange.com/questions/712454
-/

namespace OMA.S_mse_712454

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.digits 10 n).prod ≤ n := by
  sorry

end OMA.S_mse_712454

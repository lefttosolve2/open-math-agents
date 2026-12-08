import Mathlib

/-!
# 10ˣ has exactly (x + 1)² divisors

The question: why does `10ˣ` have `(x + 1)²` divisors (e.g. `1000` has `16`)? Since `10ˣ = 2ˣ · 5ˣ` with coprime factors, the divisor count is the product of the counts for `2ˣ` and `5ˣ`, each `x + 1`.

Source: https://math.stackexchange.com/questions/22755
-/

namespace OMA.S_mse_22755

theorem main : ∀ x : ℕ, (Nat.divisors (10 ^ x)).card = (x + 1) ^ 2 := by
  sorry

end OMA.S_mse_22755

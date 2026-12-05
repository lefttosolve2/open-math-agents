import Mathlib

/-!
# m · n^m > (n + 1)^m for n ≥ m ≥ 3

The question: for natural numbers `n ≥ m ≥ 3`, prove `m · n^m > (n + 1)^m`.

Source: https://math.stackexchange.com/questions/128362
-/

namespace OMA.S_mse_128362

theorem main : ∀ n m : ℕ, 3 ≤ m → m ≤ n → (n + 1) ^ m < m * n ^ m := by
  sorry

end OMA.S_mse_128362

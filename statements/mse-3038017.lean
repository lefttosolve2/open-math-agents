import Mathlib

/-!
# m even, m ≥ 4, a ≥ 2 ⟹ m^a/2 + m/2 − 1 is not prime

The question: if `m` is an even number, `m ≥ 4`, and `a ≥ 2` is an integer, then `m^a/2 + m/2 − 1` is not a prime number. (Both divisions are exact since `m` is even.) The proof shows that `m − 1` is a proper divisor greater than `1`.

Source: https://math.stackexchange.com/questions/3038017
-/

namespace OMA.S_mse_3038017

theorem main : ∀ m a : ℕ, Even m → 4 ≤ m → 2 ≤ a → ¬ Nat.Prime (m ^ a / 2 + m / 2 - 1) := by
  sorry

end OMA.S_mse_3038017

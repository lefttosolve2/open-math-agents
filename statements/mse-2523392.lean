import Mathlib

/-!
# 5 divides 2^(3n) − 3^n

The question asks: to prove by induction that `5 ∣ 2^(3n) − 3^n` for `n ≥ 1`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2523392
-/

namespace OMA.S_mse_2523392

theorem main : ∀ n : ℕ, 1 ≤ n → 5 ∣ 2 ^ (3 * n) - 3 ^ n := by
  sorry

end OMA.S_mse_2523392

import Mathlib

/-!
# n^3 − n is divisible by 6

The question asks: to prove `6 ∣ n³ − n` for `n > 0`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2806549
-/

namespace OMA.S_mse_2806549

theorem main : ∀ n : ℕ, 0 < n → 6 ∣ n ^ 3 - n := by
  sorry

end OMA.S_mse_2806549

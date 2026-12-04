import Mathlib

/-!
# 4 divides 6·7^n - 2·3^n for n ≥ 1

The question asks to prove by induction that `6·7^n - 2·3^n` is divisible by `4` for `n ≥ 1`.
Formalized over ℤ (so the subtraction is exact) for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/659020
-/

namespace OMA.S_mse_659020

theorem main : ∀ n : ℕ, 1 ≤ n → (4 : ℤ) ∣ 6 * 7 ^ n - 2 * 3 ^ n := by
  sorry

end OMA.S_mse_659020

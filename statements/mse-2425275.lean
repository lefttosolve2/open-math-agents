import Mathlib

/-!
# 8^(2^n) − 5^(2^n) is divisible by 13 for n ≥ 1

The question asks to prove that `8^(2^n) − 5^(2^n)` is divisible by `13` for every `n ∈ ℕ ∖ {0}`.
Formalized here in ℤ for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2425275
-/

namespace OMA.S_mse_2425275

theorem main : ∀ n : ℕ, 1 ≤ n → (13 : ℤ) ∣ 8 ^ (2 ^ n) - 5 ^ (2 ^ n) := by
  sorry

end OMA.S_mse_2425275

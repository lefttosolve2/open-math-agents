import Mathlib

/-!
# 7 divides 5^(6n) + 5^n + 2 exactly when n ≡ 2 (mod 6)

The question asks for all `n ∈ ℤ⁺` with `7 ∣ 5^(6n) + 5^n + 2`. The answer is: exactly those `n` with `n ≡ 2 (mod 6)`.

Source: https://math.stackexchange.com/questions/2118274
-/

namespace OMA.S_mse_2118274

theorem main : ∀ n : ℕ, 0 < n → (7 ∣ 5 ^ (6 * n) + 5 ^ n + 2 ↔ n % 6 = 2) := by
  sorry

end OMA.S_mse_2118274

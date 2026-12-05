import Mathlib

/-!
# 7 divides 2^n + 3^n exactly when n ≡ 3 (mod 6)

The question asks for all `n` for which `2^n + 3^n` is divisible by `7`. Formalized over natural `n`: this happens exactly when `n % 6 = 3`.

Source: https://math.stackexchange.com/questions/2454402
-/

namespace OMA.S_mse_2454402

theorem main : ∀ n : ℕ, 7 ∣ 2 ^ n + 3 ^ n ↔ n % 6 = 3 := by
  sorry

end OMA.S_mse_2454402

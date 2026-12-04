import Mathlib

/-!
# 64 divides 5^n − 8n² + 4n − 1

The question asks to show that `5^n − 8n² + 4n − 1` is divisible by `64` for every positive integer `n`.
Formalized here over the integers for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3128451
-/

namespace OMA.S_mse_3128451

theorem main : ∀ n : ℕ, 1 ≤ n → (64 : ℤ) ∣ (5 : ℤ) ^ n - 8 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 1 := by
  sorry

end OMA.S_mse_3128451

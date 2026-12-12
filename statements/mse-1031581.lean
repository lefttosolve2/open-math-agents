import Mathlib

/-!
# 5 divides 6^n − 5n + 4

The question asks to prove by induction that `6^n − 5n + 4` is divisible by 5 for all positive integers `n`.
Formalized here over the integers for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1031581
-/

namespace OMA.S_mse_1031581

theorem main : ∀ n : ℕ, 1 ≤ n → (5 : ℤ) ∣ (6 : ℤ) ^ n - 5 * (n : ℤ) + 4 := by
  sorry

end OMA.S_mse_1031581

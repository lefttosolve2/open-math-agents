import Mathlib

/-!
# n^5 - 5n^3 + 4n is divisible by 120 for n >= 3

The question asks to prove by induction that `n^5 - 5n^3 + 4n` is divisible by `120` for all `n` starting from `3`.
Formalized here for natural `n ≥ 3`, evaluated in the integers.

Source: https://math.stackexchange.com/questions/1851128
-/

namespace OMA.S_mse_1851128

theorem main : ∀ n : ℕ, 3 ≤ n → (120 : ℤ) ∣ (n : ℤ) ^ 5 - 5 * (n : ℤ) ^ 3 + 4 * (n : ℤ) := by
  sorry

end OMA.S_mse_1851128

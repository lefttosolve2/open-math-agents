import Mathlib

/-!
# 6 divides a^(2n+1) - a

The question asks to prove that `a^{2n+1} - a` is divisible by `6` for natural `a` and positive integers `n`.
Formalized here over `ℕ` (where `a ≤ a^{2n+1}`, so the subtraction is exact) for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1202923
-/

namespace OMA.S_mse_1202923

theorem main : ∀ a n : ℕ, 1 ≤ n → 6 ∣ a ^ (2 * n + 1) - a := by
  sorry

end OMA.S_mse_1202923

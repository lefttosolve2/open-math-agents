import Mathlib

/-!
# 8 divides 5^n + 2·3^(n-1) + 1 for n ≥ 1

The question asks to prove that `5^n + 2 · 3^(n-1) + 1` is a multiple of `8`. Formalized for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1592108
-/

namespace OMA.S_mse_1592108

theorem main : ∀ n : ℕ, 1 ≤ n → 8 ∣ 5 ^ n + 2 * 3 ^ (n - 1) + 1 := by
  sorry

end OMA.S_mse_1592108

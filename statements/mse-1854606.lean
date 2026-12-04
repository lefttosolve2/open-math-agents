import Mathlib

/-!
# 4^n - 1 is divisible by 3

The question asks to prove by induction that `4^n - 1` is divisible by `3`, starting from `n = 1`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1854606
-/

namespace OMA.S_mse_1854606

theorem main : ∀ n : ℕ, 1 ≤ n → 3 ∣ 4 ^ n - 1 := by
  sorry

end OMA.S_mse_1854606

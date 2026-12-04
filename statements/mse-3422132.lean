import Mathlib

/-!
# 2^(4^n) + 5 is divisible by 21

The question asks to prove by induction that `2^{4^n} + 5` is divisible by `21`.
Formalized here for natural `n ≥ 1` (at `n = 0` the value is `7`).

Source: https://math.stackexchange.com/questions/3422132
-/

namespace OMA.S_mse_3422132

theorem main : ∀ n : ℕ, 1 ≤ n → 21 ∣ 2 ^ (4 ^ n) + 5 := by
  sorry

end OMA.S_mse_3422132

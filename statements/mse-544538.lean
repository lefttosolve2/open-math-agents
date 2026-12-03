import Mathlib

/-!
# 15 divides 4^(2n) - 1

The question asks how to show that `4^(2n) - 1` is divisible by `15` for all `n ≥ 1`.
Formalized here: `∀ n : ℕ, 15 ∣ 4 ^ (2 * n) - 1`.

Source: https://math.stackexchange.com/questions/544538
-/

namespace OMA.S_mse_544538

theorem main : ∀ n : ℕ, 15 ∣ 4 ^ (2 * n) - 1 := by
  sorry

end OMA.S_mse_544538

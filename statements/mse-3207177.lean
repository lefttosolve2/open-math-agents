import Mathlib

/-!
# 24 divides 5^(2n) - 1

The question asks to prove that for every integer `n ≥ 0`, `24 ∣ 5^{2n} - 1`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/3207177
-/

namespace OMA.S_mse_3207177

theorem main : ∀ n : ℕ, 24 ∣ 5 ^ (2 * n) - 1 := by
  sorry

end OMA.S_mse_3207177

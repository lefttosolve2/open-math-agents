import Mathlib

/-!
# 9 divides 4^(3n) + 8

The question asks to prove that `9 ∣ 4^{3n} + 8` for all integers `n ≥ 0`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/4051540
-/

namespace OMA.S_mse_4051540

theorem main : ∀ n : ℕ, 9 ∣ 4 ^ (3 * n) + 8 := by
  sorry

end OMA.S_mse_4051540

import Mathlib

/-!
# 15 divides 21n^5 + 10n^3 + 14n

The question asks to show that `15 ∣ 21n⁵ + 10n³ + 14n` for all integers `n`.
Formalized here: `∀ n : ℤ, 15 ∣ 21 * n ^ 5 + 10 * n ^ 3 + 14 * n`.

Source: https://math.stackexchange.com/questions/1193224
-/

namespace OMA.S_mse_1193224

theorem main : ∀ n : ℤ, 15 ∣ 21 * n ^ 5 + 10 * n ^ 3 + 14 * n := by
  sorry

end OMA.S_mse_1193224

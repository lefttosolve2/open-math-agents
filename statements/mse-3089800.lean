import Mathlib

/-!
# 11 ∣ (16a + 17b)(17a + 16b) implies 121 ∣ (16a + 17b)(17a + 16b)

The question asks to prove that if `(16a + 17b)(17a + 16b)` is divisible by `11`, then it is divisible by `121`, for integers `a, b`.

Source: https://math.stackexchange.com/questions/3089800
-/

namespace OMA.S_mse_3089800

theorem main : ∀ a b : ℤ, 11 ∣ (16 * a + 17 * b) * (17 * a + 16 * b) → 121 ∣ (16 * a + 17 * b) * (17 * a + 16 * b) := by
  sorry

end OMA.S_mse_3089800

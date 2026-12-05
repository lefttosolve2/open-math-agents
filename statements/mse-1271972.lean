import Mathlib

/-!
# If 11 ∣ 2a + 3b then 11 ∣ a² − 5b²

The question asks: let `a`, `b` be integers such that `2a + 3b` is divisible by `11`; prove that `a² − 5b²` is also divisible by `11`.

Source: https://math.stackexchange.com/questions/1271972
-/

namespace OMA.S_mse_1271972

theorem main : ∀ a b : ℤ, (11 : ℤ) ∣ 2 * a + 3 * b → (11 : ℤ) ∣ a ^ 2 - 5 * b ^ 2 := by
  sorry

end OMA.S_mse_1271972

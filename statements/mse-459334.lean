import Mathlib

/-!
# 360 divides a^2(a^2 - 1)(a^2 - 4)

The question asks to prove that `360 ∣ a^2 (a^2 - 1)(a^2 - 4)`, i.e. `360 ∣ (a-2)(a-1)·a·a·(a+1)(a+2)`. Formalized for every integer `a`.

Source: https://math.stackexchange.com/questions/459334
-/

namespace OMA.S_mse_459334

theorem main : ∀ a : ℤ, (360 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) * (a ^ 2 - 4) := by
  sorry

end OMA.S_mse_459334

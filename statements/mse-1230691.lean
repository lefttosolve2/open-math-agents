import Mathlib

/-!
# 5 does not divide (a + 1)^3 - a^3

The question asks to prove that `5 ∤ (a + 1)^3 - a^3`. Formalized for every integer `a`.

Source: https://math.stackexchange.com/questions/1230691
-/

namespace OMA.S_mse_1230691

theorem main : ∀ a : ℤ, ¬ (5 : ℤ) ∣ (a + 1) ^ 3 - a ^ 3 := by
  sorry

end OMA.S_mse_1230691

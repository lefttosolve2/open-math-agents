import Mathlib

/-!
# 27^2004 + 22^2004 - 4^2004 - 1 is divisible by 299

The question asks which of `299, 296, 298, 297` divides `27^2004 + 22^2004 - 4^2004 - 1`.
Formalized here: `299` divides it, and none of `296, 298, 297` does.

Source: https://math.stackexchange.com/questions/728801
-/

namespace OMA.S_mse_728801

theorem main : (299 : ℤ) ∣ 27 ^ 2004 + 22 ^ 2004 - 4 ^ 2004 - 1 ∧ ¬ (296 : ℤ) ∣ 27 ^ 2004 + 22 ^ 2004 - 4 ^ 2004 - 1 ∧ ¬ (298 : ℤ) ∣ 27 ^ 2004 + 22 ^ 2004 - 4 ^ 2004 - 1 ∧ ¬ (297 : ℤ) ∣ 27 ^ 2004 + 22 ^ 2004 - 4 ^ 2004 - 1 := by
  sorry

end OMA.S_mse_728801

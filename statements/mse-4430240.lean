import Mathlib

/-!
# Frobenius number for coins of 4, 7 and 11

The question asks for the maximum amount that cannot be paid exactly using coins of 4, 7 and 11 paise.
Formalized here: `17` is the greatest natural number that is not of the form `4a + 7b + 11c` with `a, b, c` natural.

Source: https://math.stackexchange.com/questions/4430240
-/

namespace OMA.S_mse_4430240

theorem main : IsGreatest {n : ℕ | ¬ ∃ a b c : ℕ, 4 * a + 7 * b + 11 * c = n} 17 := by
  sorry

end OMA.S_mse_4430240

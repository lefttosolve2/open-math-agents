import Mathlib

/-!
# None of 3, 5, 7 divides r^4 + 1

The question asks: for `n = r^4 + 1` with `r` an integer, show that none of `3`, `5` and `7` divides `n`.

Source: https://math.stackexchange.com/questions/1737021
-/

namespace OMA.S_mse_1737021

theorem main : ∀ r : ℤ, ¬ (3 : ℤ) ∣ r ^ 4 + 1 ∧ ¬ (5 : ℤ) ∣ r ^ 4 + 1 ∧ ¬ (7 : ℤ) ∣ r ^ 4 + 1 := by
  sorry

end OMA.S_mse_1737021

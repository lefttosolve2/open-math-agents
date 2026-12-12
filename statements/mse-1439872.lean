import Mathlib

/-!
# If 8 does not divide x² − 1 then x is even

The question asks to prove, by contrapositive, that if `8` does not divide `x² − 1`, then `x` is even.
Formalized here for integers `x`.

Source: https://math.stackexchange.com/questions/1439872
-/

namespace OMA.S_mse_1439872

theorem main : ∀ x : ℤ, ¬ (8 : ℤ) ∣ x ^ 2 - 1 → Even x := by
  sorry

end OMA.S_mse_1439872

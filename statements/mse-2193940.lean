import Mathlib

/-!
# Remainder of 33...3 (33 digits) divided by 19

The question asks for the remainder when the number written with `33` threes is divided by `19`.
Formalized here: `(∑ i ∈ Finset.range 33, 3 * 10 ^ i) % 19 = 15`.

Source: https://math.stackexchange.com/questions/2193940
-/

namespace OMA.S_mse_2193940

theorem main : (∑ i ∈ Finset.range 33, 3 * 10 ^ i) % 19 = 15 := by
  sorry

end OMA.S_mse_2193940

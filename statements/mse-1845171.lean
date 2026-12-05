import Mathlib

/-!
# The cube of a number not a multiple of 7 is one more or one less than a multiple of 7

The question asks to show that the cube of any integer that is not a multiple of `7` is one more or one less than a multiple of `7`.
Formalized here: for an integer `n` with `¬ 7 ∣ n`, `7 ∣ n ^ 3 - 1 ∨ 7 ∣ n ^ 3 + 1`.

Source: https://math.stackexchange.com/questions/1845171
-/

namespace OMA.S_mse_1845171

theorem main : ∀ n : ℤ, ¬ (7 : ℤ) ∣ n → (7 : ℤ) ∣ n ^ 3 - 1 ∨ (7 : ℤ) ∣ n ^ 3 + 1 := by
  sorry

end OMA.S_mse_1845171

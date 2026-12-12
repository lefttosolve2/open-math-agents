import Mathlib

/-!
# Divisibility of 8^2000 + 12^2000 - 5^2000 - 1

The question asks which of `323, 221, 299, 237` divides `8^2000 + 12^2000 - 5^2000 - 1`.
Formalized here: `221` and `299` divide it, and `323` and `237` do not.

Source: https://math.stackexchange.com/questions/1986502
-/

namespace OMA.S_mse_1986502

theorem main : (221 : ℤ) ∣ 8 ^ 2000 + 12 ^ 2000 - 5 ^ 2000 - 1 ∧ (299 : ℤ) ∣ 8 ^ 2000 + 12 ^ 2000 - 5 ^ 2000 - 1 ∧ ¬ (323 : ℤ) ∣ 8 ^ 2000 + 12 ^ 2000 - 5 ^ 2000 - 1 ∧ ¬ (237 : ℤ) ∣ 8 ^ 2000 + 12 ^ 2000 - 5 ^ 2000 - 1 := by
  sorry

end OMA.S_mse_1986502

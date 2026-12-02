import Mathlib

/-!
# Remainder of 99999^99 divided by 999999

The question asks for the remainder when `99999^99` is divided by `999999`.
Formalized here: `99999 ^ 99 % 999999 = 123579`.

Source: https://math.stackexchange.com/questions/3008349
-/

namespace OMA.S_mse_3008349

theorem main : (99999 : ℕ) ^ 99 % 999999 = 123579 := by
  sorry

end OMA.S_mse_3008349

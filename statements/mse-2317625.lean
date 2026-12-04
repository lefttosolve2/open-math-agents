import Mathlib

/-!
# 6 - 2 sqrt 3 is greater than 3 sqrt 2 - 2

The question asks which of `6 - 2√3` and `3√2 - 2` is greater, without a calculator.
Formalized here as the answer: `3√2 - 2 < 6 - 2√3`.

Source: https://math.stackexchange.com/questions/2317625
-/

namespace OMA.S_mse_2317625

theorem main : 3 * Real.sqrt 2 - 2 < 6 - 2 * Real.sqrt 3 := by
  sorry

end OMA.S_mse_2317625

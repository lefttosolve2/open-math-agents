import Mathlib

/-!
# log_999 1000 is bigger than log_1000 1001

The question: which is bigger, `log_1000 1001` or `log_999 1000`? Answer: `log_999 1000`.

Source: https://math.stackexchange.com/questions/2811762
-/

namespace OMA.S_mse_2811762

theorem main : Real.logb 1000 1001 < Real.logb 999 1000 := by
  sorry

end OMA.S_mse_2811762

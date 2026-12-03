import Mathlib

/-!
# The cube root of 48√3 + 80

The question asks how to simplify `(48√3 + 80)^(1/3)` by hand (Wolfram Alpha gives `2 + 2√3`).
Formalized here: `(48 √3 + 80)^(1/3) = 2 + 2 √3` with real powers.

Source: https://math.stackexchange.com/questions/1186619
-/

namespace OMA.S_mse_1186619

theorem main : ((48 * Real.sqrt 3 + 80 : ℝ)) ^ ((1 : ℝ) / 3) = 2 + 2 * Real.sqrt 3 := by
  sorry

end OMA.S_mse_1186619

import Mathlib

/-!
# 2^{3/2} < π

The question asks how to prove `2^{3/2} < π` without writing out the decimal values of `√2` and `π`.
Formalized here with the real power `(2 : ℝ) ^ (3/2 : ℝ)`.

Source: https://math.stackexchange.com/questions/2111285
-/

namespace OMA.S_mse_2111285

theorem main : (2 : ℝ) ^ ((3 : ℝ) / 2) < Real.pi := by
  sorry

end OMA.S_mse_2111285

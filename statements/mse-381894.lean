import Mathlib

/-!
# 1/1001 + 1/3001 > 1/1000 without a calculator

The question asks how to prove, without a calculator, that `1/1001 + 1/3001 > 1/1000`.
Formalized here: the inequality `1 / 1000 < 1 / 1001 + 1 / 3001` over the reals.

Source: https://math.stackexchange.com/questions/381894
-/

namespace OMA.S_mse_381894

theorem main : (1 : ℝ) / 1000 < 1 / 1001 + 1 / 3001 := by
  sorry

end OMA.S_mse_381894

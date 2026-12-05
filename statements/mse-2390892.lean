import Mathlib

/-!
# 1/log_2 π + 1/log_5 π > 2

The question asks to prove `1/log_2 π + 1/log_5 π > 2` (knowing `π^2 < 10`).
Formalized here over `ℝ` with `Real.logb`; the bound `π^2 < 10` is derived, not assumed.

Source: https://math.stackexchange.com/questions/2390892
-/

namespace OMA.S_mse_2390892

theorem main : 2 < 1 / Real.logb 2 Real.pi + 1 / Real.logb 5 Real.pi := by
  sorry

end OMA.S_mse_2390892

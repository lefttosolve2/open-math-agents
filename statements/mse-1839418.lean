import Mathlib

/-!
# 1/(4·1976^3) - 1/(16·1976^7) > 10^(-19.76)

The question asks to prove `1/(4·1976^3) - 1/(16·1976^7) > 10^{-19.76}`.
Formalized here over `ℝ` with a real power.

Source: https://math.stackexchange.com/questions/1839418
-/

namespace OMA.S_mse_1839418

theorem main : (10 : ℝ) ^ (-19.76 : ℝ) < 1 / (4 * 1976 ^ 3) - 1 / (16 * 1976 ^ 7) := by
  sorry

end OMA.S_mse_1839418

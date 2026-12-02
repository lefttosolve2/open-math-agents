import Mathlib

/-!
# Telescoping sum of sqrt(1 + 1/n^2 + 1/(n-1)^2)

The question asks for the value of `∑_{n=2}^{2011} sqrt(1 + 1/n^2 + 1/(n-1)^2)`.
Formalized here: the sum, indexed from `0` as `sqrt(1 + 1/(k+1)^2 + 1/(k+2)^2)` for `k < 2010`,
equals `2011 - 1/2011`.

Source: https://math.stackexchange.com/questions/789078
-/

namespace OMA.S_mse_789078

theorem main : ∑ k ∈ Finset.range 2010, Real.sqrt (1 + 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 2) ^ 2) = 2011 - 1 / 2011 := by
  sorry

end OMA.S_mse_789078

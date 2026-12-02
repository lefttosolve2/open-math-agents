import Mathlib

/-!
# 1/(n+1) < log(n+1) - log(n) < 1/n

The question asks why `1/(n+1) < log(n+1) - log(n) < 1/n`.
Formalized here: for every positive natural number `n`, both inequalities hold over the reals.

Source: https://math.stackexchange.com/questions/29287
-/

namespace OMA.S_mse_29287

theorem main : ∀ n : ℕ, 0 < n → 1 / ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) - Real.log n ∧ Real.log ((n : ℝ) + 1) - Real.log n < 1 / (n : ℝ) := by
  sorry

end OMA.S_mse_29287

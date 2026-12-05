import Mathlib

/-!
# Cardinality of {0,1}^R is not that of R

The question asks for a proof that the cardinality of the set of functions `R → {0,1}` is not equal to the cardinality of `R`.
Formalized here: for `R = ℝ`, the cardinal of `ℝ → Bool` differs from the cardinal of `ℝ`.

Source: https://math.stackexchange.com/questions/733888
-/

namespace OMA.S_mse_733888

theorem main : Cardinal.mk (ℝ → Bool) ≠ Cardinal.mk ℝ := by
  sorry

end OMA.S_mse_733888

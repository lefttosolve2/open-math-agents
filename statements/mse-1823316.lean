import Mathlib

/-!
# A function with a limit at infinity need not tend to 0

The question asks to prove that if `lim_{x→∞} f(x)` exists then it equals `0`.
Formalized here as the negation of that claim: the limit can be nonzero (a constant function).

Source: https://math.stackexchange.com/questions/1823316
-/

namespace OMA.S_mse_1823316

theorem main : ¬ ∀ f : ℝ → ℝ, (∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L)) → Filter.Tendsto f Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1823316

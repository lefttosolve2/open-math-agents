import Mathlib

/-!
# A real polynomial of odd degree takes a negative value

The question (as edited by the asker): if `P(x)` is a polynomial of odd degree, there is `x₀ ∈ ℝ` with `P(x₀) < 0`. Real coefficients. If the leading coefficient is negative, `P(x) → −∞` as `x → +∞`; if it is positive, `Q(x) = P(−x)` has the same odd degree and a negative leading coefficient, so `Q` takes a negative value.

Source: https://math.stackexchange.com/questions/3070005
-/

namespace OMA.S_mse_3070005

theorem main : ∀ P : Polynomial ℝ, Odd P.natDegree → ∃ x : ℝ, P.eval x < 0 := by
  sorry

end OMA.S_mse_3070005

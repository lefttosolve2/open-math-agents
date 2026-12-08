import Mathlib

/-!
# The exponential function is not a polynomial function

The question: why is `eˣ` not in the subspace of all polynomials, despite its power series? Stated: no real polynomial `p` satisfies `p(x) = eˣ` for all real `x`. Such a `p` would satisfy `p′ = p` (both sides agree with `eˣ` everywhere), which forces `p = 0` by comparing degrees, contradicting `e⁰ = 1`.

Source: https://math.stackexchange.com/questions/1956433
-/

namespace OMA.S_mse_1956433

theorem main : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = Real.exp x := by
  sorry

end OMA.S_mse_1956433

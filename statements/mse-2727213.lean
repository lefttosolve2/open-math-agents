import Mathlib

/-!
# A bounded real polynomial is constant

The question: suppose `f` is a polynomial with `|f(x)| ≤ M` for all real `x`; prove that `f` is constant, that is, has degree `0`. A polynomial of positive degree satisfies `|f(x)| → ∞` as `x → ∞`.

Source: https://math.stackexchange.com/questions/2727213
-/

namespace OMA.S_mse_2727213

theorem main : ∀ (p : Polynomial ℝ) (M : ℝ), (∀ x : ℝ, |p.eval x| ≤ M) → p.natDegree = 0 := by
  sorry

end OMA.S_mse_2727213

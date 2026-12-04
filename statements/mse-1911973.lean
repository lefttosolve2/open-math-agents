import Mathlib

/-!
# P(x) = P(x - 1) for all real x exactly when P is constant

The question asks to find all real polynomials `P` with `P(x) = P(x - 1)`.
Formalized as: for `P : ℝ[X]`, the identity holds for all real `x` if and only if `P` is a constant polynomial.

Source: https://math.stackexchange.com/questions/1911973
-/

namespace OMA.S_mse_1911973

theorem main : ∀ P : Polynomial ℝ, (∀ x : ℝ, P.eval x = P.eval (x - 1)) ↔ ∃ c : ℝ, P = Polynomial.C c := by
  sorry

end OMA.S_mse_1911973

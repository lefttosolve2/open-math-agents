import Mathlib

/-!
# A normed space isometrically-like isomorphic to a proper dense subspace of itself

Source: https://mathoverflow.net/questions/414194
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: "Does there exist such an operator T (bounded and 1-1 on a normed space X, its
range R_T is dense in X and T^{-1} : R_T → X is bounded) which is not surjective?"

`main` formalises exactly this: there is a (real) normed space `X` and a bounded linear operator
`T : X → X` that is injective, has dense range, whose inverse on the range is bounded (equivalently,
`T` is bounded below: `‖x‖ ≤ C ‖T x‖` for all `x`), and which is not surjective. The scalar field is
taken to be ℝ (the question does not specify a field). The answer is yes: polynomial functions on
[0,1] with the sup norm, and `T` multiplication by `1 + t`.
-/

namespace OMA.S_mo_414194

theorem main : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (T : X →L[ℝ] X),
    Function.Injective T ∧ DenseRange T ∧ (∃ C : ℝ, ∀ x : X, ‖x‖ ≤ C * ‖T x‖) ∧
      ¬ Function.Surjective T := by sorry

end OMA.S_mo_414194

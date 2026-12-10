import Mathlib

namespace OMA.S_mo_284897

/-!
MathOverflow 284897: Vandermonde matrix is totally positive
https://mathoverflow.net/questions/284897

Every square minor of a Vandermonde matrix with strictly increasing positive
nodes `0 < x_0 < x_1 < ⋯ < x_{k-1}` and strictly increasing nonnegative
integer exponents `0 ≤ a_0 < a_1 < ⋯ < a_{k-1}` has strictly positive determinant.
-/

theorem main :
    ∀ (k : ℕ) (x : Fin k → ℝ) (a : Fin k → ℕ),
      (∀ i, 0 < x i) → StrictMono x → StrictMono a →
      0 < (Matrix.of fun i j : Fin k => (x i) ^ (a j)).det := by
  sorry

end OMA.S_mo_284897

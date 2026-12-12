import Mathlib

/-!
# There are three pairwise non-isomorphic rings with 4 elements

The question: is it true that there are at least three mutually non-isomorphic rings with `4` elements? Yes: `ℤ/4`, `ℤ/2 × ℤ/2` and the field `𝔽₄` (`GaloisField 2 2`). In `ℤ/4`, `2 ≠ 0`, while `2 = 0` in the other two; and `ℤ/2 × ℤ/2` has zero divisors `(1, 0)·(0, 1) = 0`, which the field `𝔽₄` does not.

Source: https://math.stackexchange.com/questions/279388
-/

namespace OMA.S_mse_279388

theorem main : ∃ (R S T : Type) (_ : Ring R) (_ : Ring S) (_ : Ring T), Nat.card R = 4 ∧ Nat.card S = 4 ∧ Nat.card T = 4 ∧ IsEmpty (R ≃+* S) ∧ IsEmpty (R ≃+* T) ∧ IsEmpty (S ≃+* T) := by
  sorry

end OMA.S_mse_279388

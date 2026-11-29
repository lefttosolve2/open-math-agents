import Mathlib

/-!
# A normed space isometric to a proper dense subspace of itself

Source: https://mathoverflow.net/questions/414194
Credit: @marcusbuffett

Question (MathOverflow 414194, 2022). Does there exist a bounded injective linear operator `T` on
a normed space `X` whose range is dense in `X`, whose inverse `T⁻¹ : T(X) → X` is bounded, and
which is not surjective? (For a Banach space `X` this is impossible, since the range would be
closed.)

`main` states the positive answer, over the real numbers.

Conventions:
* `T` is a continuous linear map `E →L[ℝ] E`; boundedness of `T⁻¹` on the range is the
  inequality `‖x‖ ≤ C * ‖T x‖` for some constant `C`.
* "Range dense" is `DenseRange T`.
-/

namespace OMA.S_mo_414194

/-- There is a real normed space `E` with a bounded injective operator `T` that has dense range
and bounded inverse on its range but is not surjective. -/
theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (T : E →L[ℝ] E),
      Function.Injective T ∧ DenseRange T ∧ (∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖T x‖) ∧
        ¬ Function.Surjective T := by
  sorry

end OMA.S_mo_414194

import Mathlib

/-!
# If ℝ is a countable union of closed sets, one has nonempty interior

The question asks to prove that if `ℝ` is a countable union of closed sets, then at least one of them has nonempty interior.
Formalized here for a countable family of closed subsets of `ℝ`.

Source: https://math.stackexchange.com/questions/1523642
-/

namespace OMA.S_mse_1523642

theorem main : ∀ (ι : Type) [Countable ι] (F : ι → Set ℝ), (∀ i, IsClosed (F i)) → (⋃ i, F i) = Set.univ → ∃ i, (interior (F i)).Nonempty := by
  sorry

end OMA.S_mse_1523642

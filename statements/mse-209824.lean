import Mathlib

/-!
# An open set lies inside the interior of its closure, but need not equal it

The question: is an open set `A` equal to the interior of its closure? The asker has shown `A ⊆ int(cl A)`. Both parts are stated: the inclusion holds for every open set of every topological space, and equality fails in `ℝ`, for `A = ℝ ∖ {0}`, whose closure is `ℝ`.

Source: https://math.stackexchange.com/questions/209824
-/

namespace OMA.S_mse_209824

theorem main : (∀ (X : Type) [TopologicalSpace X] (U : Set X), IsOpen U → U ⊆ interior (closure U)) ∧ ¬ ∀ U : Set ℝ, IsOpen U → interior (closure U) = U := by
  sorry

end OMA.S_mse_209824

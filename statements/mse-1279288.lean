import Mathlib

/-!
# A superset of an infinite set is infinite

The question asks: to show that if `B` is not finite and `B ⊆ A`, then `A` is not finite.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1279288
-/

namespace OMA.S_mse_1279288

theorem main : ∀ (α : Type) (A B : Set α), ¬ B.Finite → B ⊆ A → ¬ A.Finite := by
  sorry

end OMA.S_mse_1279288

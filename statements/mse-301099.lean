import Mathlib

/-!
# The empty set is contained in every Cartesian product

The question asks: whether `∅ ⊆ A × B` for all sets `A, B`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/301099
-/

namespace OMA.S_mse_301099

theorem main : ∀ (α β : Type) (A : Set α) (B : Set β), (∅ : Set (α × β)) ⊆ A ×ˢ B := by
  sorry

end OMA.S_mse_301099

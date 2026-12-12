import Mathlib

/-!
# The image of a smaller set is contained in the image of a larger set

The question asks for the relationship between `f(A)` and `f(B)` when `A ⊆ B`.
Formalized here: if `A ⊆ B` then `f(A) ⊆ f(B)`.

Source: https://math.stackexchange.com/questions/2401152
-/

namespace OMA.S_mse_2401152

theorem main : ∀ (α β : Type) (f : α → β) (A B : Set α), A ⊆ B → f '' A ⊆ f '' B := by
  sorry

end OMA.S_mse_2401152

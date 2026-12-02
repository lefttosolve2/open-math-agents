import Mathlib

/-!
# The intersection of the family {A, B} is A ∩ B

The question asks for a proof that `⋂ {A, B} = A ∩ B`.
Formalized here: for sets `A, B` of a type `α`, the intersection of the family `{A, B}` is `A ∩ B`.

Source: https://math.stackexchange.com/questions/1493533
-/

namespace OMA.S_mse_1493533

theorem main : ∀ (α : Type) (A B : Set α), ⋂₀ ({A, B} : Set (Set α)) = A ∩ B := by
  sorry

end OMA.S_mse_1493533

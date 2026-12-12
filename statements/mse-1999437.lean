import Mathlib

/-!
# A - B = ((A union B) - (A intersect B)) - (B - A)

The question asks for a proof that `A - B = ((A ∪ B) - (A ∩ B)) - (B - A)` for any sets `A` and `B`.
Formalized here: that equality of sets.

Source: https://math.stackexchange.com/questions/1999437
-/

namespace OMA.S_mse_1999437

theorem main : ∀ (α : Type) (A B : Set α), A \ B = ((A ∪ B) \ (A ∩ B)) \ (B \ A) := by
  sorry

end OMA.S_mse_1999437

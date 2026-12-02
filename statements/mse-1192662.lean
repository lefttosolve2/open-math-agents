import Mathlib

/-!
# (A - B) ∩ C = (A ∩ C) - (B ∩ C)

The question asks for a proof that intersection distributes over set difference: `(A - B) ∩ C = (A ∩ C) - (B ∩ C)`.
Formalized here: for sets `A B C` in any type, `(A \ B) ∩ C = (A ∩ C) \ (B ∩ C)`.

Source: https://math.stackexchange.com/questions/1192662
-/

namespace OMA.S_mse_1192662

theorem main : ∀ (α : Type) (A B C : Set α), (A \ B) ∩ C = (A ∩ C) \ (B ∩ C) := by
  sorry

end OMA.S_mse_1192662

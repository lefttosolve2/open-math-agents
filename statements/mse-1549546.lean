import Mathlib

/-!
# A is a subset of B iff A = A intersect B iff B = A union B

The question asks for a strategy to prove `A ⊂ B ⇔ A = A ∩ B ⇔ B = A ∪ B`.
Formalized here: `A ⊆ B` is equivalent to `A = A ∩ B`, and to `B = A ∪ B`.

Source: https://math.stackexchange.com/questions/1549546
-/

namespace OMA.S_mse_1549546

theorem main : ∀ (α : Type) (A B : Set α), (A ⊆ B ↔ A = A ∩ B) ∧ (A ⊆ B ↔ B = A ∪ B) := by
  sorry

end OMA.S_mse_1549546

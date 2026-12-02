import Mathlib

/-!
# Commutative, associative and distributive laws of sets

The question asks for proofs of the commutative, associative and distributive laws for sets.
Formalized here: commutativity of union and intersection, associativity of union, and distributivity of
intersection over union.

Source: https://math.stackexchange.com/questions/1532168
-/

namespace OMA.S_mse_1532168

theorem main : ∀ (α : Type) (A B C : Set α), A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A ∧ (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  sorry

end OMA.S_mse_1532168

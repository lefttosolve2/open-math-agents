import Mathlib

/-!
# (A ∪ B) ∖ (C ∖ A) = A ∪ (B ∖ C)

The question: prove the set identity `(A ∪ B) ∖ (C ∖ A) = A ∪ (B ∖ C)`. Stated for subsets of an arbitrary type. Elementwise: `x` is in the left side iff `(x ∈ A ∨ x ∈ B) ∧ (x ∈ C → x ∈ A)`, which is equivalent to `x ∈ A ∨ (x ∈ B ∧ x ∉ C)`.

Source: https://math.stackexchange.com/questions/1051816
-/

namespace OMA.S_mse_1051816

theorem main : ∀ (α : Type) (A B C : Set α), (A ∪ B) \ (C \ A) = A ∪ (B \ C) := by
  sorry

end OMA.S_mse_1051816

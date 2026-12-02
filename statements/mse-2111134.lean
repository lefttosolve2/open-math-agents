import Mathlib

/-!
# (B \ A) ∪ A = B iff A ⊆ B

The question asks to show that for sets `A` and `B`, `(B \ A) ∪ A = B` if and only if `A ⊆ B`.
Formalized here: for `A B : Set α`, `(B \ A) ∪ A = B ↔ A ⊆ B`.

Source: https://math.stackexchange.com/questions/2111134
-/

namespace OMA.S_mse_2111134

theorem main : ∀ (α : Type) (A B : Set α), (B \ A) ∪ A = B ↔ A ⊆ B := by
  sorry

end OMA.S_mse_2111134

import Mathlib

/-!
# (A ∪ B) − (C ∪ D) ⊆ (A − C) ∪ (B − D)

The question: show `(A ∪ B) − (C ∪ D) ⊆ (A − C) ∪ (B − D)` (used in Rudin for the Lebesgue measure). Stated for sets in any type. An element of the left side is in `A` or `B` and in neither `C` nor `D`.

Source: https://math.stackexchange.com/questions/1423056
-/

namespace OMA.S_mse_1423056

theorem main : ∀ (α : Type) (A B C D : Set α), (A ∪ B) \ (C ∪ D) ⊆ (A \ C) ∪ (B \ D) := by
  sorry

end OMA.S_mse_1423056

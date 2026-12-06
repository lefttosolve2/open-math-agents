import Mathlib

/-!
# A ∖ (B ∖ C) = (A ∖ B) ∪ (A ∩ B ∩ C)

The question: show `A ∖ (B ∖ C) = (A ∖ B) ∪ (A ∩ B ∩ C)`. Stated for sets in any type. `x ∈ A ∖ (B ∖ C)` means `x ∈ A` and (`x ∉ B` or `x ∈ C`); split on `x ∈ B`.

Source: https://math.stackexchange.com/questions/1442445
-/

namespace OMA.S_mse_1442445

theorem main : ∀ (α : Type) (A B C : Set α), A \ (B \ C) = (A \ B) ∪ (A ∩ B ∩ C) := by
  sorry

end OMA.S_mse_1442445

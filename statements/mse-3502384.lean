import Mathlib

/-!
# (A ∩ B) ∩ (B ∩ C) = A ∩ B ∩ C

The question asks: how `(A ∩ B) ∩ (B ∩ C)` leads to `A ∩ B ∩ C`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/3502384
-/

namespace OMA.S_mse_3502384

theorem main : ∀ (α : Type) (A B C : Set α), (A ∩ B) ∩ (B ∩ C) = A ∩ B ∩ C := by
  sorry

end OMA.S_mse_3502384

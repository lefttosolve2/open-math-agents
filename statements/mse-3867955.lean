import Mathlib

/-!
# B subset of A implies A minus (A minus B) equals B

The question asks for a check of the proof that `B ⊆ A` gives `A ∖ (A ∖ B) = B`.
Formalized here: for sets `A B` with `B ⊆ A`, `A \ (A \ B) = B`.

Source: https://math.stackexchange.com/questions/3867955
-/

namespace OMA.S_mse_3867955

theorem main : ∀ (α : Type) (A B : Set α), B ⊆ A → A \ (A \ B) = B := by
  sorry

end OMA.S_mse_3867955

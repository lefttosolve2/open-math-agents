import Mathlib

/-!
# A ∩ B = ∅ implies B ⊆ Aᶜ

The question asks: whether `A ∩ B = ∅` implies `B ⊆ Aᶜ`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1382863
-/

namespace OMA.S_mse_1382863

theorem main : ∀ (α : Type) (A B : Set α), A ∩ B = ∅ → B ⊆ Aᶜ := by
  sorry

end OMA.S_mse_1382863

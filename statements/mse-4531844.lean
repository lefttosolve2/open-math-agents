import Mathlib

/-!
# Aᶜ ∩ (A ∪ B) = (A ∪ Bᶜ)ᶜ

The question asks: to prove `Aᶜ ∩ (A ∪ B) = (A ∪ Bᶜ)ᶜ`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/4531844
-/

namespace OMA.S_mse_4531844

theorem main : ∀ (α : Type) (A B : Set α), Aᶜ ∩ (A ∪ B) = (A ∪ Bᶜ)ᶜ := by
  sorry

end OMA.S_mse_4531844

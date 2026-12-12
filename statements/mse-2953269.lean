import Mathlib

/-!
# Aᶜ ∪ B ⊆ (A − B)ᶜ

The question asks: to prove `Aᶜ ∪ B ⊆ (A \ B)ᶜ`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2953269
-/

namespace OMA.S_mse_2953269

theorem main : ∀ (α : Type) (A B : Set α), Aᶜ ∪ B ⊆ (A \ B)ᶜ := by
  sorry

end OMA.S_mse_2953269

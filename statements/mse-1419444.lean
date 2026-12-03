import Mathlib

/-!
# S1 union S2 equals the complement of the intersection of complements

The question asks to show that `S₁ ∪ S₂ = (S̄₁ ∩ S̄₂)‾`.
Formalized here: for sets `S T`, `S ∪ T = (Sᶜ ∩ Tᶜ)ᶜ`.

Source: https://math.stackexchange.com/questions/1419444
-/

namespace OMA.S_mse_1419444

theorem main : ∀ (α : Type) (S T : Set α), S ∪ T = (Sᶜ ∩ Tᶜ)ᶜ := by
  sorry

end OMA.S_mse_1419444

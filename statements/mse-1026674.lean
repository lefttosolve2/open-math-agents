import Mathlib

/-!
# Preimage of the complement

The question asks: to show `f⁻¹(Xᶜ) = (f⁻¹(X))ᶜ`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1026674
-/

namespace OMA.S_mse_1026674

theorem main : ∀ (α β : Type) (f : α → β) (X : Set β), f ⁻¹' Xᶜ = (f ⁻¹' X)ᶜ := by
  sorry

end OMA.S_mse_1026674

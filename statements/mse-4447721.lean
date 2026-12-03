import Mathlib

/-!
# If g composed with f is injective then f is injective

The question asks for a proof that if `g ∘ f` is injective then `f` is injective.
Formalized here: that statement for functions between types.

Source: https://math.stackexchange.com/questions/4447721
-/

namespace OMA.S_mse_4447721

theorem main : ∀ (α β γ : Type) (f : α → β) (g : β → γ), Function.Injective (g ∘ f) → Function.Injective f := by
  sorry

end OMA.S_mse_4447721

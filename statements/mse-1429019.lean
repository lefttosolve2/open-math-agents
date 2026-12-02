import Mathlib

/-!
# Cartesian product of bijective functions is bijective

The question asks for a proof that the Cartesian product `f × g` of bijective functions is bijective.
Formalized here: if `f : α → β` and `g : γ → δ` are bijective then `Prod.map f g` is bijective.

Source: https://math.stackexchange.com/questions/1429019
-/

namespace OMA.S_mse_1429019

theorem main : ∀ (α β γ δ : Type) (f : α → β) (g : γ → δ), Function.Bijective f → Function.Bijective g → Function.Bijective (Prod.map f g) := by
  sorry

end OMA.S_mse_1429019

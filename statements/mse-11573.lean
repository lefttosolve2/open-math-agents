import Mathlib

/-!
# If g ∘ f is onto and g is one-to-one, then f is onto

The question asks to prove that if `g ∘ f` is onto and `g` is one-to-one then `f` is onto.
Formalized here for functions between arbitrary types.

Source: https://math.stackexchange.com/questions/11573
-/

namespace OMA.S_mse_11573

theorem main : ∀ (X Y Z : Type) (f : X → Y) (g : Y → Z), Function.Injective g → Function.Surjective (g ∘ f) → Function.Surjective f := by
  sorry

end OMA.S_mse_11573

import Mathlib

/-!
# If g ∘ f is injective then f is injective

The question asks whether injectivity of a composition implies injectivity of one of the functions.
Formalized here: if `g ∘ f` is injective then `f` is injective.

Source: https://math.stackexchange.com/questions/1324627
-/

namespace OMA.S_mse_1324627

theorem main : ∀ (A B C : Type) (f : A → B) (g : B → C), Function.Injective (g ∘ f) → Function.Injective f := by
  sorry

end OMA.S_mse_1324627

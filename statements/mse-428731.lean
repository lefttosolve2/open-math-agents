import Mathlib

/-!
# g ∘ f injective implies f injective; must g be injective?

The question asks: if `g ∘ f` is one-to-one, prove `f` is one-to-one, and decide whether `g` must also be one-to-one.
Formalized here: for all maps `f : α → β`, `g : β → γ` with `g ∘ f` injective, `f` is injective; and it is not true that `g` must be injective.

Source: https://math.stackexchange.com/questions/428731
-/

namespace OMA.S_mse_428731

theorem main : (∀ (α β γ : Type) (f : α → β) (g : β → γ), Function.Injective (g ∘ f) → Function.Injective f) ∧ ¬ (∀ (α β γ : Type) (f : α → β) (g : β → γ), Function.Injective (g ∘ f) → Function.Injective g) := by
  sorry

end OMA.S_mse_428731

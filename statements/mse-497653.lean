import Mathlib

/-!
# If f ∘ g is injective then g is injective

The question asks whether injectivity of `f(g(x))` forces `g` to be injective.
Formalized here: for `f : β → γ` and `g : α → β`, if `f ∘ g` is injective then so is `g`.

Source: https://math.stackexchange.com/questions/497653
-/

namespace OMA.S_mse_497653

theorem main : ∀ (α β γ : Type) (f : β → γ) (g : α → β), Function.Injective (f ∘ g) → Function.Injective g := by
  sorry

end OMA.S_mse_497653

import Mathlib

/-!
# f(Aᶜ) = f(A)ᶜ for a bijective f

The question asks whether `f(A^c) = f(A)^c` when `f` is bijective.
Formalized here: for a bijective `f : α → β` and `A ⊆ α`, `f '' Aᶜ = (f '' A)ᶜ`.

Source: https://math.stackexchange.com/questions/2211655
-/

namespace OMA.S_mse_2211655

theorem main : ∀ (α β : Type) (f : α → β), Function.Bijective f → ∀ A : Set α, f '' Aᶜ = (f '' A)ᶜ := by
  sorry

end OMA.S_mse_2211655

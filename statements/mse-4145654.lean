import Mathlib

/-!
# For injective f, f(X \ A) ⊆ Y \ f(A)

The question asks to show that if `f : X → Y` is injective and `A ⊆ X`, then `f(X \ A) ⊆ Y \ f(A)`.
Formalized here: `f '' Aᶜ ⊆ (f '' A)ᶜ`.

Source: https://math.stackexchange.com/questions/4145654
-/

namespace OMA.S_mse_4145654

theorem main : ∀ (X Y : Type) (f : X → Y) (A : Set X), Function.Injective f → f '' Aᶜ ⊆ (f '' A)ᶜ := by
  sorry

end OMA.S_mse_4145654

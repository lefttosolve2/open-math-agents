import Mathlib

/-!
# Every function is an injective function composed with a surjective one

The question asks to prove that any function factors as a surjection followed by an injection.
Formalized here: for `f : α → β` there is a type `γ`, a surjection `g : α → γ` and an injection `h : γ → β` with `f = h ∘ g`.

Source: https://math.stackexchange.com/questions/1834758
-/

namespace OMA.S_mse_1834758

theorem main : ∀ (α β : Type) (f : α → β), ∃ (γ : Type) (g : α → γ) (h : γ → β), Function.Surjective g ∧ Function.Injective h ∧ f = h ∘ g := by
  sorry

end OMA.S_mse_1834758

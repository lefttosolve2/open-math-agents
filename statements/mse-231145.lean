import Mathlib

/-!
# f(S ∩ T) ⊆ f(S) ∩ f(T)

The question asks for a proof that `f(S ∩ T) ⊆ f(S) ∩ f(T)`.
Formalized here: for a function `f : α → β` and sets `S T : Set α`, `f '' (S ∩ T) ⊆ f '' S ∩ f '' T`.

Source: https://math.stackexchange.com/questions/231145
-/

namespace OMA.S_mse_231145

theorem main : ∀ (α β : Type) (f : α → β) (S T : Set α), f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  sorry

end OMA.S_mse_231145

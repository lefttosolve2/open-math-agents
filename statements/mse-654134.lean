import Mathlib

/-!
# span(S₁ ∪ S₂) = span S₁ + span S₂

The question asks for a proof that `span(S₁ ∪ S₂) = span(S₁) + span(S₂)` for subsets of a vector space.
Formalized here: for a vector space `V` over a field `K` and sets `S₁, S₂ ⊆ V`, `Submodule.span K (S₁ ∪ S₂) = Submodule.span K S₁ ⊔ Submodule.span K S₂`.

Source: https://math.stackexchange.com/questions/654134
-/

namespace OMA.S_mse_654134

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (S₁ S₂ : Set V), Submodule.span K (S₁ ∪ S₂) = Submodule.span K S₁ ⊔ Submodule.span K S₂ := by
  sorry

end OMA.S_mse_654134

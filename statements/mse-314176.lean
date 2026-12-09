import Mathlib

/-!
# If G = H₁ ∪ H₂ for subgroups, then G = H₁ or G = H₂

The question: let `H₁, H₂` be two subgroups of `G`. Show that `G = H₁ ∪ H₂ ⟹ G = H₁ ∨ G = H₂`. Formalized as: if every element lies in `H₁` or `H₂`, then `H₁ = ⊤` or `H₂ = ⊤`.

Source: https://math.stackexchange.com/questions/314176
-/

namespace OMA.S_mse_314176

theorem main : ∀ (G : Type*) [Group G] (H₁ H₂ : Subgroup G), (∀ g : G, g ∈ H₁ ∨ g ∈ H₂) → H₁ = ⊤ ∨ H₂ = ⊤ := by
  sorry

end OMA.S_mse_314176

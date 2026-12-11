import Mathlib

/-!
# In a finite group, a nonempty subset closed under multiplication is a subgroup

The question: `G` is a finite group and `∅ ≠ H ⊆ G` with `ab ∈ H` for all `a, b ∈ H`; prove `H ≤ G`. Every positive power of `a ∈ H` lies in `H`, and `a⁻¹ = a^{2·ord(a) − 1}`, so `H` is closed under inverses; then `1 = a·a⁻¹ ∈ H`.

Source: https://math.stackexchange.com/questions/3396165
-/

namespace OMA.S_mse_3396165

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Set G), H.Nonempty → (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) → ∃ K : Subgroup G, (K : Set G) = H := by
  sorry

end OMA.S_mse_3396165

import Mathlib

/-!
# If |A| + |B| > |G| for subsets of a finite group, then G = AB

The question: let `A, B` be two subsets of a finite group `G`. If `|A| + |B| > |G|`, show that `G = AB`. Formalized with finsets: every `g ∈ G` is `a * b` with `a ∈ A`, `b ∈ B`. The proof: `A` and `{g b⁻¹ : b ∈ B}` cannot be disjoint.

Source: https://math.stackexchange.com/questions/304033
-/

namespace OMA.S_mse_304033

theorem main : ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (A B : Finset G), Fintype.card G < A.card + B.card → ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  sorry

end OMA.S_mse_304033

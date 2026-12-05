import Mathlib

/-!
# A subset of ℤ closed under + with a positive and a negative element is a subgroup

The question: let `G` be a subset of `ℤ` with at least one positive and one negative element, such that `a + b ∈ G` whenever `a, b ∈ G`. Show that `G` is a group under `+`. Associativity is inherited from `ℤ`, so the content is that `0 ∈ G` and `G` is closed under negation.

Source: https://math.stackexchange.com/questions/87352
-/

namespace OMA.S_mse_87352

theorem main : ∀ G : Set ℤ, (∃ p ∈ G, 0 < p) → (∃ q ∈ G, q < 0) → (∀ a ∈ G, ∀ b ∈ G, a + b ∈ G) → (0 : ℤ) ∈ G ∧ ∀ a ∈ G, -a ∈ G := by
  sorry

end OMA.S_mse_87352

import Mathlib

/-!
# Comeager subsets of Cantor space and a partition of the natural numbers

Source: https://mathoverflow.net/questions/198807
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: if `G ⊆ 2^ℕ` is comeager, then there is a partition `ℕ = A₀ ∪ A₁`,
`A₀ ∩ A₁ = ∅`, and sets `B₀ ⊆ A₀`, `B₁ ⊆ A₁` such that for every `A ⊆ ℕ`, if either
`A ∩ A₀ = B₀` or `A ∩ A₁ = B₁`, then `A ∈ G`.

`main` formalises exactly this sentence. Conventions: `2^ℕ` is `ℕ → Bool` with the product
topology (Cantor space); comeager means membership in `residual`; a subset `A ⊆ ℕ` is identified
with its characteristic function `x : ℕ → Bool` (`x n = true ↔ n ∈ A`), which is how `A ∈ G`
is read. The answer proves this using the Talagrand / Jalali-Naini interval partition lemma
for meagre sets.
-/

namespace OMA.S_mo_198807

theorem main : ∀ G : Set (ℕ → Bool), G ∈ residual (ℕ → Bool) →
    ∃ A₀ A₁ B₀ B₁ : Set ℕ, Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = Set.univ ∧ B₀ ⊆ A₀ ∧ B₁ ⊆ A₁ ∧
      ∀ A : Set ℕ, (A ∩ A₀ = B₀ ∨ A ∩ A₁ = B₁) →
        ∀ x : ℕ → Bool, (∀ n, x n = true ↔ n ∈ A) → x ∈ G := by sorry

end OMA.S_mo_198807

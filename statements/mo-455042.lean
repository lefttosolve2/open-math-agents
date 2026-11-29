import Mathlib

/-!
# Bounds for sets with no square sum of two distinct elements

Source: https://mathoverflow.net/questions/455042

Let `M(n)` be the largest size of a subset of `{1, ..., n}` in which no two
distinct elements sum to a square. Then `M(n) ≥ ⌊(n + 2)/3⌋` and
`2 M(n) + ⌊√(n + 1)⌋² ≤ 2 n + 2`. The upper bound pairs numbers summing to the
largest square at most `n + 1`.
-/

namespace OMA.S_mo_455042

def squareSumFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k : ℕ, x + y ≠ k ^ 2

theorem main : ∀ n : ℕ,
    (∃ A ⊆ Finset.Icc 1 n, squareSumFree A ∧ A.card = (n + 2) / 3) ∧
    (∀ A ⊆ Finset.Icc 1 n, squareSumFree A →
      2 * A.card + (n + 1).sqrt ^ 2 ≤ 2 * n + 2) := by
  sorry

end OMA.S_mo_455042

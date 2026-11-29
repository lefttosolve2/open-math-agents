import Mathlib

namespace OMA.S_mo_491333

/-- Let `G` be a bipartite multigraph with parts `L = U = Fin n`, given by its edge multiplicities
`M i j`, in which every vertex has degree `n - 1`. Can the edges of `G` be decomposed into `n`
matchings `P 0, …, P (n-1)`, each of size `n - 1`, whose multiset union is the edge multiset of
`G`? (A matching is given by its edge multiplicities: every vertex lies on at most one edge.) -/
theorem main :
    ∀ (n : ℕ) (M : Fin n → Fin n → ℕ), (∀ i, ∑ j, M i j = n - 1) → (∀ j, ∑ i, M i j = n - 1) →
      ∃ P : Fin n → Fin n → Fin n → ℕ,
        (∀ k i, ∑ j, P k i j ≤ 1) ∧ (∀ k j, ∑ i, P k i j ≤ 1) ∧
        (∀ k, ∑ i, ∑ j, P k i j = n - 1) ∧ (∀ i j, ∑ k, P k i j = M i j) := by
  sorry

end OMA.S_mo_491333

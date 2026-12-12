import Mathlib

/-!
# A family of pairwise disjoint nonempty subsets of an n-set has at most n members

The maximum size of a collection of nonempty, pairwise disjoint subsets of an `n`-element set is
`n`. Formalized: any such collection has at most `n` members.

Source: https://math.stackexchange.com/questions/2513920
-/

namespace OMA.S_mse_2513920

theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ s ∈ F, s.Nonempty) → (F : Set (Finset (Fin n))).PairwiseDisjoint id →
    F.card ≤ n := by
  sorry

end OMA.S_mse_2513920

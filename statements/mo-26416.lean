import Mathlib

namespace OMA.S_mo_26416

/-- Tychonoff's Theorem: an arbitrary product of compact topological spaces is compact. -/
theorem main :
    ∀ {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)],
      (∀ i, CompactSpace (X i)) → CompactSpace (∀ i, X i) := by
  sorry

end OMA.S_mo_26416

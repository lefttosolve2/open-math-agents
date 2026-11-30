import Mathlib

/-!
# Interior of the fixed set in a compact homogeneous space

Source: https://mathoverflow.net/questions/302412
Formalization by @nickpon.

The criterion is that an open normal subgroup has an orbit fixed pointwise
by K. Such an orbit is clopen. This implies the negative answer in the
connected effective case, and also describes the disconnected case.
-/

namespace OMA.S_mo_302412

def fixed {G : Type*} [Group G] (H K : Subgroup G) : Set (G ⧸ H) :=
  {x | ∀ k ∈ K, k • x = x}

theorem main : ∀ {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.SeparableSpace G] [Infinite G] (H K : Subgroup G),
    IsClosed (H : Set G) → IsClosed (K : Set G) →
    (∀ k : G, (∀ x : G ⧸ H, k • x = x) → k = 1) → K ≠ ⊥ →
    ((interior (fixed H K)).Nonempty ↔
      ∃ (L : Subgroup G) (x : G ⧸ H), L.Normal ∧ IsOpen (L : Set G) ∧
        ∀ l ∈ L, l • x ∈ fixed H K) := by
  sorry

end OMA.S_mo_302412

import Mathlib

open scoped BigOperators

namespace OMA.S_mo_45772

/-- Count each normal subgroup of the source and subgroup of the target
with weight equal to the number of isomorphisms from the quotient to the
subgroup. -/
noncomputable def quotientSubgroupCount (G H : Type) [Group G] [Group H]
    [Finite G] [Finite H] : ℕ := by
  classical
  letI := Fintype.ofFinite {N : Subgroup G // N.Normal}
  letI := Fintype.ofFinite (Subgroup H)
  exact ∑ N : {N : Subgroup G // N.Normal}, ∑ K : Subgroup H,
    letI := N.property
    Nat.card ((G ⧸ N.val) ≃* K)

/-- A criterion for equality of the two homomorphism counts using the
normal-subgroup and subgroup lattices and the isomorphism counts of their
quotients and subgroups. -/
theorem main :
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      (Nat.card (G →* H) = Nat.card (H →* G)) ↔
        quotientSubgroupCount G H = quotientSubgroupCount H G := by
  sorry

end OMA.S_mo_45772

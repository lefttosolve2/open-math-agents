import Mathlib

namespace OMA.S_mo_41955

/-- First Isomorphism Theorem for Groups: for any group homomorphism `φ : G →* H`,
the quotient `G ⧸ φ.ker` is isomorphic to the range `φ.range`. -/
theorem main :
    ∀ {G H : Type} [Group G] [Group H] (φ : G →* H),
      Nonempty (G ⧸ φ.ker ≃* φ.range) := by
  sorry

end OMA.S_mo_41955

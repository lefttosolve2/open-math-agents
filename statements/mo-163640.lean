import Mathlib

namespace OMA.S_mo_163640

/-- Cayley's Theorem: every group `G` admits an injective group homomorphism into the
symmetric group `Equiv.Perm G`. -/
theorem main :
    ∀ (G : Type) [Group G], ∃ φ : G →* Equiv.Perm G, Function.Injective φ := by
  sorry

end OMA.S_mo_163640

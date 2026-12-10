import Mathlib

namespace OMA.S_mo_18716

/-- Sylow's third theorem (congruence part): for any finite group `G` and any prime `p`,
the number of Sylow `p`-subgroups of `G` is congruent to `1` modulo `p`. -/
theorem main :
    ∀ (p : ℕ) (G : Type) [Group G] [Fintype G] [Fact (Nat.Prime p)],
      Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  sorry

end OMA.S_mo_18716

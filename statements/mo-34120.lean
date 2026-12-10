import Mathlib

namespace OMA.S_mo_34120

/-- Sylow's First Theorem: if `G` is a finite group and `p ^ n` divides `|G|` for a prime `p`,
then `G` has a subgroup of cardinality `p ^ n`. -/
theorem main :
    ∀ {G : Type} [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] (n : ℕ),
      p ^ n ∣ Fintype.card G → ∃ H : Subgroup G, Nat.card H = p ^ n := by
  sorry

end OMA.S_mo_34120

import OMAReductions.R_oeis_a002620_R2_H1_R1

/-!
# The left Oppermann interval through 20000

The bounded claim continues the verified table through 449. The tail
retains the original statement for all larger indices.
-/

namespace OMA.R_oeis_a002620_R2_H1_R1_H2_R1

/-- Every left interval has a prime in the extended finite range. -/
def H1 : Prop :=
  ∀ m : ℕ, 449 < m → m ≤ 20000 → ∃ p : ℕ, p.Prime ∧ m*m < p ∧ p < m*m+m

/-- The left half of Oppermann's conjecture beyond the new bound. -/
def H2 : Prop :=
  ∀ m : ℕ, 20000 < m → ∃ p : ℕ, p.Prime ∧ m*m < p ∧ p < m*m+m

theorem main : H1 → H2 → OMA.R_oeis_a002620_R2_H1_R1.H2 := by
  intro finite tail m hlo
  rcases le_or_gt m 20000 with hhi | hhi
  · exact finite m hlo hhi
  · exact tail m hhi

end OMA.R_oeis_a002620_R2_H1_R1_H2_R1

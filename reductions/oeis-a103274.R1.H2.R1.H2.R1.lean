import OMAReductions.R_oeis_a103274_R1_H2_R1

/-!
# Certify A103274 through 200000

The finite interval starts immediately after the previous witness table.
The remaining hypothesis concerns only primes beyond the new bound.
-/

namespace OMA.R_oeis_a103274_R1_H2_R1_H2_R1

/-- The extended finite window. -/
def H1 : Prop :=
  ∀ p : ℕ, 550 < p → p ≤ 200000 → p.Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2*q+r

/-- The open tail beyond the extended window. -/
def H2 : Prop :=
  ∀ p : ℕ, 200000 < p → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2*q+r

theorem main : H1 → H2 → OMA.R_oeis_a103274_R1_H2_R1.H2 := by
  intro finite tail p hlo hp
  rcases le_or_gt p 200000 with hhi | hhi
  · exact finite p hlo hhi hp
  · exact tail p hhi hp

end OMA.R_oeis_a103274_R1_H2_R1_H2_R1

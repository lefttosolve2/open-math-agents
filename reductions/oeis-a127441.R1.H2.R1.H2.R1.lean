import OMAReductions.R_oeis_a127441_R1_H2_R1

/-! Cover the next finite range with intervals ending at checked primes. -/

namespace OMA.R_oeis_a127441_R1_H2_R1_H2_R1

/-- Certify the square-root bound from 267 through 1000000. -/
def H1 : Prop := ∀ n : ℕ, 266 < n → n ≤ 1000000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

/-- The square-root bound at every larger index. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a127441_R1_H2_R1.H2 := by
  intro finite tail n hn
  by_cases hu : n ≤ 1000000
  · exact finite n hn hu
  · exact tail n (by omega)

end OMA.R_oeis_a127441_R1_H2_R1_H2_R1

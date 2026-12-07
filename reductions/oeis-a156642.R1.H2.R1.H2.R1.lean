import OMAReductions.R_oeis_a156642_R1_H2_R1

namespace OMA.R_oeis_a156642_R1_H2_R1_H2_R1

/-- Every integer from 451 through 30000 has the required two-prime representation. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 30000 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4*n+2

/-- Beyond 30000, the terms for which the direct representation using 3 is unavailable. -/
def H2 : Prop := ∀ n : ℕ, 30000 < n → ¬ (4*n-1).Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4*n+2

theorem main : H1 → H2 → OMA.R_oeis_a156642_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  rcases le_or_gt n 30000 with h | h
  · exact h1 n hlo h
  by_cases hp : (4*n-1).Prime
  · exact ⟨3, 4*n-1, Nat.prime_three, hp, by decide, by omega, by omega⟩
  · exact h2 n h hp

end OMA.R_oeis_a156642_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a397619_R1_H2_R1

namespace OMA.R_oeis_a397619_R1_H2_R1_H2_R1

/-- Two prime witnesses for each odd modulus from 5001 through 20001. -/
def H1 : Prop := ∀ n : ℕ, 2500 ≤ n → n ≤ 10000 →
  ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
    Nat.Prime ((2 * n + 1) * (2 * a + 2) + 1) ∧
    Nat.Prime ((2 * n + 1) * (2 * b + 2) + 1)

/-- Two prime witnesses for each larger odd modulus. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
    Nat.Prime ((2 * n + 1) * (2 * a + 2) + 1) ∧
    Nat.Prime ((2 * n + 1) * (2 * b + 2) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1.H2 := by
  intro finite tail n hn
  rcases le_or_gt n 10000 with h | h
  · exact finite n (by omega) h
  · exact tail n h

end OMA.R_oeis_a397619_R1_H2_R1_H2_R1

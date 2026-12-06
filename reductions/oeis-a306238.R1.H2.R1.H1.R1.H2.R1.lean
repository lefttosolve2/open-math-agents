import OMAReductions.R_oeis_a306238_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1

/-- Odd factorial quotients through 1024. -/
def H1 : Prop := ∀ n : ℕ, 80 < n → n ≤ 1024 →
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * n ∧ Odd (n.factorial / j)

/-- Odd factorial quotients for every larger index. -/
def H2 : Prop := ∀ n : ℕ, 1024 < n →
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * n ∧ Odd (n.factorial / j)

theorem main : H1 → H2 → OMA.R_oeis_a306238_R1_H2_R1_H1_R1.H2 := by
  intro finite tail n hn
  rcases le_or_gt n 1024 with h | h
  · exact finite n hn h
  · exact tail n h

end OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1

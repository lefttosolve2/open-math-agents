import OMAReductions.R_oeis_a182049_R1_H2_R1

namespace OMA.R_oeis_a182049_R1_H2_R1_H2_R1

/-- Every factorial from 81 through 512 is decimal-pandigital. -/
def H1 : Prop := ∀ n : ℕ, 80 < n → n ≤ 512 → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 n.factorial

/-- The remaining factorials above 512. -/
def H2 : Prop := ∀ n : ℕ, 512 < n → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 n.factorial

theorem main : H1 → H2 → OMA.R_oeis_a182049_R1_H2_R1.H2 := by
  intro finite tail n hn
  rcases le_or_gt n 512 with lo | hi
  · exact finite n hn lo
  · exact tail n hi

end OMA.R_oeis_a182049_R1_H2_R1_H2_R1

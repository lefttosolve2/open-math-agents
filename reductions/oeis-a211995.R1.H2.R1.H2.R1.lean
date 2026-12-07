import OMAReductions.R_oeis_a211995_R1_H2_R1

namespace OMA.R_oeis_a211995_R1_H2_R1_H2_R1
open OMA.S_oeis_a211995

/-- Positivity from 81 through 65536. -/
def H1 : Prop := ∀ n : ℕ, 80 < n → n ≤ 65536 → 0 < a n

/-- Positivity above the finite range. -/
def H2 : Prop := ∀ n : ℕ, 65536 < n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a211995_R1_H2_R1.H2 := by
  intro finite tail n hn _
  rcases Nat.lt_or_ge 65536 n with hgt | hle
  · exact tail n hgt
  · exact finite n hn hle

end OMA.R_oeis_a211995_R1_H2_R1_H2_R1

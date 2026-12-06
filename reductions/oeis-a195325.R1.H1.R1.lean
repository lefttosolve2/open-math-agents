import OMAReductions.R_oeis_a195325_R1

namespace OMA.R_oeis_a195325_R1_H1_R1

open OMA.S_oeis_a195325

/-- Primality up to 100 follows by exhibiting one gap for each scale. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → (a n).Prime

/-- Existence of a gap at the remaining scales, stated through the least witness. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a195325_R1.H1 := by
  intro finite tail n hn
  rcases le_or_gt n 100 with hsmall | hlarge
  · exact finite n hn hsmall
  · exact tail n hlarge

end OMA.R_oeis_a195325_R1_H1_R1

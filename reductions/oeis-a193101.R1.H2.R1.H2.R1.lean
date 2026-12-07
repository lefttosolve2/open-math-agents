import OMAReductions.R_oeis_a193101_R1_H2_R1

namespace OMA.R_oeis_a193101_R1_H2_R1_H2_R1

open OMA.S_oeis_a193101

/-- The extension from 451 through 50000. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 50000 →
  ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e

/-- Remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n →
  ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e

theorem main : H1 → H2 → OMA.R_oeis_a193101_R1_H2_R1.H2 := by
  intro first rest n hlo
  exact (le_or_gt n 50000).elim (first n hlo) (rest n)

end OMA.R_oeis_a193101_R1_H2_R1_H2_R1

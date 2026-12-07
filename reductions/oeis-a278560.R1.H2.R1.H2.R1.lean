import OMAReductions.R_oeis_a278560_R1_H2_R1

namespace OMA.R_oeis_a278560_R1_H2_R1_H2_R1

open OMA.S_oeis_a278560

/-- The extension from 451 through 55000. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 55000 →
  ∃ w m : ℕ, IsTerm m ∧ n = w^2 + m

/-- Remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 55000 < n →
  ∃ w m : ℕ, IsTerm m ∧ n = w^2 + m

theorem main : H1 → H2 → OMA.R_oeis_a278560_R1_H2_R1.H2 := by
  intro first rest n hlo
  exact (le_or_gt n 55000).elim (first n hlo) (rest n)

end OMA.R_oeis_a278560_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a303401_R1_H2_R1

namespace OMA.R_oeis_a303401_R1_H2_R1_H2_R1

/-- The extension from 351 through 50000. -/
def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 50000 →
  ∃ a b c d : ℕ, a * (3*a - 1) / 2 + b * (3*b - 1) / 2 + 3^c + 3^d = n

/-- The remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n →
  ∃ a b c d : ℕ, a * (3*a - 1) / 2 + b * (3*b - 1) / 2 + 3^c + 3^d = n

theorem main : H1 → H2 → OMA.R_oeis_a303401_R1_H2_R1.H2 := by
  intro first rest n hlo _
  exact (le_or_gt n 50000).elim (first n hlo) (rest n)

end OMA.R_oeis_a303401_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a338686_R1_H2_R1

namespace OMA.R_oeis_a338686_R1_H2_R1_H2_R1

/-- The extension from 351 through 65000. -/
def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 65000 →
  ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x^5 + y^2 + z^2 / 7 = n

/-- Remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 65000 < n →
  ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x^5 + y^2 + z^2 / 7 = n

theorem main : H1 → H2 → OMA.R_oeis_a338686_R1_H2_R1.H2 := by
  intro first rest n hlo _
  exact (le_or_gt n 65000).elim (first n hlo) (rest n)

end OMA.R_oeis_a338686_R1_H2_R1_H2_R1

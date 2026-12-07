import OMAReductions.R_oeis_a270559_R1_H2_R1

namespace OMA.R_oeis_a270559_R1_H2_R1_H2_R1

/-- Signed quartic witnesses from 451 through 50000. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 50000 →
  ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
    (n : ℤ) = x^4 + x^3 + (y : ℤ)^2 + (z * (z + 1) / 2 : ℕ)

/-- The remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n →
  ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
    (n : ℤ) = x^4 + x^3 + (y : ℤ)^2 + (z * (z + 1) / 2 : ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1_H2_R1.H2 := by
  intro first rest n hlo _
  exact (le_or_gt n 50000).elim (first n hlo) (rest n)

end OMA.R_oeis_a270559_R1_H2_R1_H2_R1

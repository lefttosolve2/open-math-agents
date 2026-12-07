import OMAReductions.R_oeis_a306225_R1_H2_R1

namespace OMA.R_oeis_a306225_R1_H2_R1_H2_R1

open OMA.S_oeis_a306225

/-- The extension from 451 through 32850. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 32850 →
  ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
    (n : ℤ) = w + x^5 + pen y + pen z

/-- The extension from 32851 through 65000. -/
def H2 : Prop := ∀ n : ℕ, 32850 < n → n ≤ 65000 →
  ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
    (n : ℤ) = w + x^5 + pen y + pen z

/-- Remaining inputs beyond the verified range. -/
def H3 : Prop := ∀ n : ℕ, 65000 < n →
  ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
    (n : ℤ) = w + x^5 + pen y + pen z

theorem main : H1 → H2 → H3 → OMA.R_oeis_a306225_R1_H2_R1.H2 := by
  intro first second rest n hlo _
  rcases le_or_gt n 32850 with h | h
  · exact first n hlo h
  exact (le_or_gt n 65000).elim (second n h) (rest n)

end OMA.R_oeis_a306225_R1_H2_R1_H2_R1

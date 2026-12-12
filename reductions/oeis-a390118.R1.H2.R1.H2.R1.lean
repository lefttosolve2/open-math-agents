import OMAReductions.R_oeis_a390118_R1_H2_R1

namespace OMA.R_oeis_a390118_R1_H2_R1_H2_R1

/-- The extension from 401 through 1600. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 1600 →
  ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p^2

/-- Remaining inputs beyond the verified range. -/
def H2 : Prop := ∀ n : ℕ, 1600 < n →
  ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p^2

theorem main : H1 → H2 → OMA.R_oeis_a390118_R1_H2_R1.H2 := by
  intro first rest n hlo _
  exact (le_or_gt n 1600).elim (first n hlo) (rest n)

end OMA.R_oeis_a390118_R1_H2_R1_H2_R1

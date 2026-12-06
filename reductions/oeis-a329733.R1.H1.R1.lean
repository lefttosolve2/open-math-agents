import OMAReductions.R_oeis_a329733_R1

namespace OMA.R_oeis_a329733_R1_H1_R1

open OMA.S_oeis_a329733

/-- Record exclusion for sets contained in an interval of at most three integers. -/
def H1 : Prop := ∀ n : ℕ, a732 n ≤ n + 2 → (∀ k < n, a k < a n) →
  n = 0 ∨ (n.Prime ∧ n ≠ 2)

/-- Record exclusion for the remaining, wider intervals. -/
def H2 : Prop := ∀ n : ℕ, n + 2 < a732 n → (∀ k < n, a k < a n) →
  n = 0 ∨ (n.Prime ∧ n ≠ 2)

theorem main : H1 → H2 → OMA.R_oeis_a329733_R1.H1 := by
  intro narrow wide n hrecord
  rcases le_or_gt (a732 n) (n + 2) with hn | hn
  · exact narrow n hn hrecord
  · exact wide n hn hrecord

end OMA.R_oeis_a329733_R1_H1_R1

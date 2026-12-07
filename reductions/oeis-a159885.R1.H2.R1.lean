import OMAReductions.R_oeis_a159885_R1

namespace OMA.R_oeis_a159885_R1_H2_R1

open OMA.S_oeis_a159885
open scoped Function

/-- Every index from 1001 through 99998 attains the required weight. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 99998 →
  ∃ k : ℕ, binWeight (f^[k] (2*n+1)) ≤ binWeight n

/-- The starting indices beyond 99998. -/
def H2 : Prop := ∀ n : ℕ, 99998 < n →
  ∃ k : ℕ, binWeight (f^[k] (2*n+1)) ≤ binWeight n

theorem main : H1 → H2 → OMA.R_oeis_a159885_R1.H2 := by
  intro h1 h2 n hlo
  exact (le_or_gt n 99998).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a159885_R1_H2_R1

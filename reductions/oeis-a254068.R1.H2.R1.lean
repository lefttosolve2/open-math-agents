import OMAReductions.R_oeis_a254068_R1

namespace OMA.R_oeis_a254068_R1_H2_R1

open OMA.S_oeis_a254068
open scoped Function

/-- Every starting index from 1001 through 50000 reaches one. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 50000 →
  ∃ k : ℕ, F^[k] (4*n-3) = 1

/-- The starting indices beyond 50000. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n →
  ∃ k : ℕ, F^[k] (4*n-3) = 1

theorem main : H1 → H2 → OMA.R_oeis_a254068_R1.H2 := by
  intro h1 h2 n hlo
  exact (le_or_gt n 50000).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a254068_R1_H2_R1

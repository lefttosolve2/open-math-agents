import OMAReductions.R_oeis_a113547_R1
import Mathlib

/-! Split at n = 4, the least value in the range. -/

namespace OMA.R_oeis_a113547_R1_H2_R1

open OMA.S_oeis_a113547

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → T n 4 = 2 ^ (n - 4) + 3 ^ (n - 3) + 4 ^ (n - 4)
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → T n 4 = 2 ^ (n - 4) + 3 ^ (n - 3) + 4 ^ (n - 4)
theorem main : H1 → H2 → OMA.R_oeis_a113547_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 4
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a113547_R1_H2_R1

import OMAReductions.R_oeis_a116943_R1
import Mathlib
namespace OMA.R_oeis_a116943_R1_H1_R1
open OMA.S_oeis_a116943
def H1 : Prop := ∀ n : ℕ, n ≤ 48 → 9 ≤ n → n = 9 → 0 < a n
def H2 : Prop := ∀ n : ℕ, n ≤ 48 → 9 ≤ n → n ≠ 9 → 0 < a n
theorem main : H1 → H2 → OMA.R_oeis_a116943_R1.H1 := by
  intro h1 h2 n h48 h9
  by_cases h : n = 9
  · exact h1 n h48 h9 h
  · exact h2 n h48 h9 h
end OMA.R_oeis_a116943_R1_H1_R1

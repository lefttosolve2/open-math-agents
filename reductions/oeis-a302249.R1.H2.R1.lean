import OMAReductions.R_oeis_a302249_R1
import Mathlib
namespace OMA.R_oeis_a302249_R1_H2_R1

open OMA.S_oeis_a302249

def H1 : Prop := ∀ n, 1 ≤ n → Odd (a n) → n = 1 → a n ≤ 63
def H2 : Prop := ∀ n, 1 ≤ n → Odd (a n) → n ≠ 1 → a n ≤ 63
theorem main : H1 → H2 → OMA.R_oeis_a302249_R1.H2 := by
  intro h1 h2 n hn hodd
  by_cases h : n = 1
  · exact h1 n hn hodd h
  · exact h2 n hn hodd h
end OMA.R_oeis_a302249_R1_H2_R1

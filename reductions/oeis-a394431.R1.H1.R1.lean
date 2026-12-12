import OMAReductions.R_oeis_a394431_R1
import Mathlib
namespace OMA.R_oeis_a394431_R1_H1_R1

open OMA.S_oeis_a394431

def H1 : Prop := ∀ n : ℕ, 8 < n → n = 9 → (n/2+1) ∈ {b | maximizer n b}
def H2 : Prop := ∀ n : ℕ, 8 < n → n ≠ 9 → (n/2+1) ∈ {b | maximizer n b}
theorem main : H1 → H2 → OMA.R_oeis_a394431_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 9
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a394431_R1_H1_R1

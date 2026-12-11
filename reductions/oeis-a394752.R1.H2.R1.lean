import OMAReductions.R_oeis_a394752_R1
import Mathlib
namespace OMA.R_oeis_a394752_R1_H2_R1
open OMA.S_oeis_a394752
def H1 : Prop := ∀ n : ℕ, 287 ≤ n → n = 287 → G n ≠ 0
def H2 : Prop := ∀ n : ℕ, 287 ≤ n → n ≠ 287 → G n ≠ 0
theorem main : H1 → H2 → OMA.R_oeis_a394752_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 287
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a394752_R1_H2_R1

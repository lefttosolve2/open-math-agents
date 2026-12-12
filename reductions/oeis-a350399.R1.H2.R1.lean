import OMAReductions.R_oeis_a350399_R1
import Mathlib
namespace OMA.R_oeis_a350399_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 22000 < n → n = 22001 → 0 < OMA.S_oeis_a350399.a n
def H2 : Prop := ∀ n : ℕ, 22000 < n → n ≠ 22001 → 0 < OMA.S_oeis_a350399.a n
theorem main : H1 → H2 → OMA.R_oeis_a350399_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 22001
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a350399_R1_H2_R1

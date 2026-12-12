import OMAReductions.R_oeis_a132399_R1
import Mathlib
namespace OMA.R_oeis_a132399_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, n ≠ 216 → 70000 < n → n = 70001 → 0 < OMA.S_oeis_a132399.a n
def H2 : Prop := ∀ n : ℕ, n ≠ 216 → 70000 < n → n ≠ 70001 → 0 < OMA.S_oeis_a132399.a n
theorem main : H1 → H2 → OMA.R_oeis_a132399_R1.H2 := by
  intro h1 h2 n h216 hn
  by_cases h : n = 70001
  · exact h1 n h216 hn h
  · exact h2 n h216 hn h
end OMA.R_oeis_a132399_R1_H2_R1

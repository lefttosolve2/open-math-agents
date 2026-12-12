import OMAReductions.R_oeis_a258661_R1_H2_R1
import Mathlib

open OMA.S_oeis_a258661

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a258661_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 100000 < n → n % 6 = 0 → ¬ Rep n → n = 100001 → ∃ a : ℕ, n = a ^ 2
def H2 : Prop := ∀ n : ℕ, 100000 < n → n % 6 = 0 → ¬ Rep n → n ≠ 100001 → ∃ a : ℕ, n = a ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a258661_R1_H2_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 100001
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_oeis_a258661_R1_H2_R1_H1_R1

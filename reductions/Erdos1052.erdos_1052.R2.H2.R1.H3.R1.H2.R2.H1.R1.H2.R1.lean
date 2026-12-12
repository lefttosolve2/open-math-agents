import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1
import Mathlib

open scoped BigOperators Classical

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 1
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1

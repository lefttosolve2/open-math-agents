import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card → n.primeFactors.card ≤ 7 → n = 6 → False
def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card → n.primeFactors.card ≤ 7 → n ≠ 6 → False
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 6
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1

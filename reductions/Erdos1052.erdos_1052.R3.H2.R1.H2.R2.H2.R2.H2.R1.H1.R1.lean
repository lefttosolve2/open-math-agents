import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → n.primeFactors.card ≤ (n / 2 ^ padicValNat 2 n).primeFactors.card + 1
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → n.primeFactors.card ≤ (n / 2 ^ padicValNat 2 n).primeFactors.card + 1
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 1
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

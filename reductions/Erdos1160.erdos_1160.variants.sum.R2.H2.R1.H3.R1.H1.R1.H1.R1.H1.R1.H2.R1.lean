import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Filter Finset Erdos1160

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m = 3 → 2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m ≠ 3 → 2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)
theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hA hB m
  intro h1
  by_cases h : m = 3
  · exact hA m h1 h
  · exact hB m h1 h
end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

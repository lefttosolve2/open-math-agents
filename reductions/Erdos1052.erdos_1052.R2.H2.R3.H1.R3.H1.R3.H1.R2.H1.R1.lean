import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2
import Mathlib

open scoped Classical

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H1_R1

def H1 : Prop := ∀ (n : ℕ) (S : Finset ℕ), 0 < n → (∀ p ∈ S, 0 < p) → n = 1 → (S.filter (fun p => p ∣ n)).card ≤ n
def H2 : Prop := ∀ (n : ℕ) (S : Finset ℕ), 0 < n → (∀ p ∈ S, 0 < p) → n ≠ 1 → (S.filter (fun p => p ∣ n)).card ≤ n
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2.H1 := by
  intro hA hB n S
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n S h1 h2 h
  · exact hB n S h1 h2 h
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H1_R1

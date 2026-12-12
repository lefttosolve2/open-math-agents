import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Erdos414

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 16000 < n → n ≤ 25000 → n = 16001 → ∃ i j : ℕ, h^[i] n = h^[j] 1
def H2 : Prop := ∀ n : ℕ, 16000 < n → n ≤ 25000 → n ≠ 16001 → ∃ i j : ℕ, h^[i] n = h^[j] 1
theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 16001
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib

open Finset
open scoped Classical

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3_H2_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m = 1 → ∃ X₀ : ℕ, ∀ X ≥ X₀, m * ((range X).filter Nat.Prime).card ≤ X
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → m ≠ 1 → ∃ X₀ : ℕ, ∀ X ≥ X₀, m * ((range X).filter Nat.Prime).card ≤ X
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro hA hB m
  intro h1
  by_cases h : m = 1
  · exact hA m h1 h
  · exact hB m h1 h
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3_H2_R1

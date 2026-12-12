import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ A : ℕ, 1 ≤ A → A = 1 → ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((range X).filter Nat.Prime).card ≤ X
def H2 : Prop := ∀ A : ℕ, 1 ≤ A → A ≠ 1 → ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((range X).filter Nat.Prime).card ≤ X
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB A
  intro h1
  by_cases h : A = 1
  · exact hA A h1 h
  · exact hB A h1 h
end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

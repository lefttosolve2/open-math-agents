import OMAReductions.R_Erdos954_erdos_954_R1
import Mathlib

/-! Split at the least positive m. -/

namespace OMA.R_Erdos954_erdos_954_R1_H2_R1

open Erdos954

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m = 1 → ∃ C N₀ : ℕ, ∀ x ≥ N₀,
    (solutionCount x - x) ^ (4 * m) ≤ C * x ^ (m + 4)
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → m ≠ 1 → ∃ C N₀ : ℕ, ∀ x ≥ N₀,
    (solutionCount x - x) ^ (4 * m) ≤ C * x ^ (m + 4)
theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_R1.H2 := by
  intro hA hB m hm
  by_cases h : m = 1
  · exact hA m hm h
  · exact hB m hm h
end OMA.R_Erdos954_erdos_954_R1_H2_R1

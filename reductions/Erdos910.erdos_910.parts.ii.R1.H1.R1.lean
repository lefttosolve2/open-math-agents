import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_Erdos910_erdos_910_parts_ii_R1_H1_R1

open scoped Cardinal

def H1 : Prop := ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → 2 ≤ n → n = 2 →
        (interior X).Nonempty →
          𝔠 < Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
            Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}
def H2 : Prop := ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → 2 ≤ n → n ≠ 2 →
        (interior X).Nonempty →
          𝔠 < Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
            Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}
theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_ii_R1.H1 := by
  intro hA hB n X hc h2
  by_cases h : n = 2
  · exact hA n X hc h2 h
  · exact hB n X hc h2 h
end OMA.R_Erdos910_erdos_910_parts_ii_R1_H1_R1

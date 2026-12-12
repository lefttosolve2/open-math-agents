import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1
import Mathlib

/-! Split at the least admissible k. -/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H1_R1

open BurningNumberConjecture SimpleGraph

def H1 : Prop := ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → Fintype.card V = k ^ 2 →
        3 ≤ k → k = 3 → (∃ c, 3 ≤ (T.neighborSet c).ncard ∧ ∀ v, v ≠ c → (T.neighborSet v).ncard ≤ 2) →
        burningNumber T ≤ k
def H2 : Prop := ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → Fintype.card V = k ^ 2 →
        3 ≤ k → k ≠ 3 → (∃ c, 3 ≤ (T.neighborSet c).ncard ∧ ∀ v, v ≠ c → (T.neighborSet v).ncard ≤ 2) →
        burningNumber T ≤ k
theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R1.H1 := by
  intro hA hB k V _ T htree hcard h3 hwit
  by_cases h : k = 3
  · exact hA k V T htree hcard h3 h hwit
  · exact hB k V T htree hcard h3 h hwit
end OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H1_R1

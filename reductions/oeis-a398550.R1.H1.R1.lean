import OMAReductions.R_oeis_a398550_R1
import Mathlib

/-! Split at the least n at or above 4. -/

namespace OMA.R_oeis_a398550_R1_H1_R1

open OMA.S_oeis_a398550

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → greedyMaximum n ∈ {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m}
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → greedyMaximum n ∈ {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m}
theorem main : H1 → H2 → OMA.R_oeis_a398550_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 4
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a398550_R1_H1_R1

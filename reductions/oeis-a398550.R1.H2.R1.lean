import OMAReductions.R_oeis_a398550_R1
import Mathlib

/-! Split at the least n at or above 4. -/

namespace OMA.R_oeis_a398550_R1_H2_R1

open OMA.S_oeis_a398550

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → ∀ m ∈ {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m}, m ≤ greedyMaximum n
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → ∀ m ∈ {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m}, m ≤ greedyMaximum n
theorem main : H1 → H2 → OMA.R_oeis_a398550_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 4
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a398550_R1_H2_R1

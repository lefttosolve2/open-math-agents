import OMAReductions.R_oeis_a260113_R1
import Mathlib

/-! Split at the least n at or above 6. -/

namespace OMA.R_oeis_a260113_R1_H2_R1

open OMA.S_oeis_a260113

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n = 6 → ∀ k ∈
    {k : ℕ | ∃ queens : Finset (Fin n × Fin n), valid queens ∧ queens.card = k}, k ≤ 4 * n / 3
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n ≠ 6 → ∀ k ∈
    {k : ℕ | ∃ queens : Finset (Fin n × Fin n), valid queens ∧ queens.card = k}, k ≤ 4 * n / 3
theorem main : H1 → H2 → OMA.R_oeis_a260113_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 6
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a260113_R1_H2_R1

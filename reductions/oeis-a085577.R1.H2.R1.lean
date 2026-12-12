import OMAReductions.R_oeis_a085577_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a085577_R1_H2_R1

open OMA.S_oeis_a085577

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 5 → n = 1 → ∀ k ∈
        {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ manhattan x y}, k ≤ (n ^ 2 + 4) / 5
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 5 → n ≠ 1 → ∀ k ∈
        {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ manhattan x y}, k ≤ (n ^ 2 + 4) / 5
theorem main : H1 → H2 → OMA.R_oeis_a085577_R1.H2 := by
  intro hA hB n hn h5
  by_cases h : n = 1
  · exact hA n hn h5 h
  · exact hB n hn h5 h
end OMA.R_oeis_a085577_R1_H2_R1

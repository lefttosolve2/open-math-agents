import OMAReductions.R_oeis_a036496_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a036496_R1_H2_R1

open OMA.S_oeis_a036496

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → ∀ p ∈ {p : ℕ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        (hexGraph.induce (S : Set (ℤ × ℤ))).Connected ∧ perimeter S = p}, 2 * a n ≤ p
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∀ p ∈ {p : ℕ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        (hexGraph.induce (S : Set (ℤ × ℤ))).Connected ∧ perimeter S = p}, 2 * a n ≤ p
theorem main : H1 → H2 → OMA.R_oeis_a036496_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a036496_R1_H2_R1

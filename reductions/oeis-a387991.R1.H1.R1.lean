import OMAReductions.R_oeis_a387991_R1
import Mathlib

/-! Split at the least n in the window. -/

namespace OMA.R_oeis_a387991_R1_H1_R1

open OMA.S_oeis_a387991

def H1 : Prop := ∀ n : ℕ, 3070 ≤ n → n ≤ 200000 → n = 3070 → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
        n = i * prime i + j * prime j + k * prime k + m * prime m
def H2 : Prop := ∀ n : ℕ, 3070 ≤ n → n ≤ 200000 → n ≠ 3070 → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
        n = i * prime i + j * prime j + k * prime k + m * prime m
theorem main : H1 → H2 → OMA.R_oeis_a387991_R1.H1 := by
  intro hA hB n h3070 h200000
  by_cases h : n = 3070
  · exact hA n h3070 h200000 h
  · exact hB n h3070 h200000 h
end OMA.R_oeis_a387991_R1_H1_R1

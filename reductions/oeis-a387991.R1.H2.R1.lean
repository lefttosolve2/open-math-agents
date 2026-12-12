import OMAReductions.R_oeis_a387991_R1
import Mathlib

/-! Split the tail at its first value. -/

namespace OMA.R_oeis_a387991_R1_H2_R1

open OMA.S_oeis_a387991

def H1 : Prop := ∀ n : ℕ, 200000 < n → n = 200001 → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
        n = i * prime i + j * prime j + k * prime k + m * prime m
def H2 : Prop := ∀ n : ℕ, 200000 < n → n ≠ 200001 → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
        n = i * prime i + j * prime j + k * prime k + m * prime m
theorem main : H1 → H2 → OMA.R_oeis_a387991_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 200001
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a387991_R1_H2_R1

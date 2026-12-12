import OMAReductions.R_oeis_a395495_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a395495_R1_H2_R1

open OMA.S_oeis_a395495

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → ∀ m ∈ {k : ℕ | ∃ container : Finset Cell, Universal n container ∧ container.card = k}, (if n ≤ 3 then 2 * n - 1 else n * (n - 1) / 2 + 3) ≤ m
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∀ m ∈ {k : ℕ | ∃ container : Finset Cell, Universal n container ∧ container.card = k}, (if n ≤ 3 then 2 * n - 1 else n * (n - 1) / 2 + 3) ≤ m
theorem main : H1 → H2 → OMA.R_oeis_a395495_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a395495_R1_H2_R1

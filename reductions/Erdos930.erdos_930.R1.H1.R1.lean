import OMAReductions.R_Erdos930_erdos_930_R1
import Mathlib

/-! Split at the least admissible k. -/

namespace OMA.R_Erdos930_erdos_930_R1_H1_R1

open Erdos930 Finset

def H1 : Prop := ∀ n k : ℕ, 0 ≤ n → 2 ≤ k → k = 2 → ¬ IsPower (∏ m ∈ Icc (n + 1) (n + k), m)
def H2 : Prop := ∀ n k : ℕ, 0 ≤ n → 2 ≤ k → k ≠ 2 → ¬ IsPower (∏ m ∈ Icc (n + 1) (n + k), m)
theorem main : H1 → H2 → OMA.R_Erdos930_erdos_930_R1.H1 := by
  intro hA hB n k hn hk
  by_cases h : k = 2
  · exact hA n k hn hk h
  · exact hB n k hn hk h
end OMA.R_Erdos930_erdos_930_R1_H1_R1

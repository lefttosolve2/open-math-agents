import OMAReductions.R_oeis_a397621_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a397621_R1_H2_R1

open OMA.S_oeis_a397621

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {L : ℕ | RecurrenceOrder n L}, (2^(n.log2+1)-n) ≤ m
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {L : ℕ | RecurrenceOrder n L}, (2^(n.log2+1)-n) ≤ m
theorem main : H1 → H2 → OMA.R_oeis_a397621_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a397621_R1_H2_R1

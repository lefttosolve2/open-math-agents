import OMAReductions.R_oeis_a257317_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a257317_R1_H1_R1

open OMA.S_oeis_a257317

def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 0 < n → n = 1 → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 0 < n → n ≠ 1 → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b
theorem main : H1 → H2 → OMA.R_oeis_a257317_R1.H1 := by
  intro h1 h2 n h300 hn
  by_cases h : n = 1
  · exact h1 n h300 hn h
  · exact h2 n h300 hn h
end OMA.R_oeis_a257317_R1_H1_R1

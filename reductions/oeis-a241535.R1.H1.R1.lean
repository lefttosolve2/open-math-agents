import OMAReductions.R_oeis_a241535_R1
import Mathlib

/-! Split at the least even semiprime above 22. -/

namespace OMA.R_oeis_a241535_R1_H1_R1

open OMA.S_oeis_a241535

def H1 : Prop := ∀ n : ℕ, n ≤ 600 → IsSemiprime n → Even n → 22 < n → n = 26 → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b
def H2 : Prop := ∀ n : ℕ, n ≤ 600 → IsSemiprime n → Even n → 22 < n → n ≠ 26 → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b
theorem main : H1 → H2 → OMA.R_oeis_a241535_R1.H1 := by
  intro h1 h2 n h600 hs he h22
  by_cases h : n = 26
  · exact h1 n h600 hs he h22 h
  · exact h2 n h600 hs he h22 h
end OMA.R_oeis_a241535_R1_H1_R1

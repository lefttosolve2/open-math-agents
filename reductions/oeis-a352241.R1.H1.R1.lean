import OMAReductions.R_oeis_a352241_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a352241_R1_H1_R1

open OMA.S_oeis_a352241

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → proposed n ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card=k}
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → proposed n ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card=k}
theorem main : H1 → H2 → OMA.R_oeis_a352241_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a352241_R1_H1_R1

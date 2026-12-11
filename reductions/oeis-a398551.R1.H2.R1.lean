import OMAReductions.R_oeis_a398551_R1
import Mathlib

/-! Split at the least even n above 628. -/

namespace OMA.R_oeis_a398551_R1_H2_R1

open OMA.S_oeis_a398551

def H1 : Prop := ∀ n : ℕ, 628 < n → Even n → n = 630 → ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n
def H2 : Prop := ∀ n : ℕ, 628 < n → Even n → n ≠ 630 → ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n
theorem main : H1 → H2 → OMA.R_oeis_a398551_R1.H2 := by
  intro h1 h2 n hn hev
  by_cases h : n = 630
  · exact h1 n hn hev h
  · exact h2 n hn hev h
end OMA.R_oeis_a398551_R1_H2_R1

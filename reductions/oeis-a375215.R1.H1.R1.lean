import OMAReductions.R_oeis_a375215_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a375215_R1_H1_R1

open OMA.S_oeis_a375215

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → n = 1 → ∃ k : ℕ, n = 2 ^ k
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → n ≠ 1 → ∃ k : ℕ, n = 2 ^ k
theorem main : H1 → H2 → OMA.R_oeis_a375215_R1.H1 := by
  intro h1 h2 n hn hne
  by_cases h : n = 1
  · exact h1 n hn hne h
  · exact h2 n hn hne h
end OMA.R_oeis_a375215_R1_H1_R1

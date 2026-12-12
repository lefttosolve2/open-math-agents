import OMAReductions.R_oeis_a400802_R1
import Mathlib

/-! Split at the least even n above 1. -/

namespace OMA.R_oeis_a400802_R1_H1_R1

open OMA.S_oeis_a400802

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → n = 2 → a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → n ≠ 2 → a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0)
theorem main : H1 → H2 → OMA.R_oeis_a400802_R1.H1 := by
  intro h1 h2 n hn hev
  by_cases h : n = 2
  · exact h1 n hn hev h
  · exact h2 n hn hev h
end OMA.R_oeis_a400802_R1_H1_R1

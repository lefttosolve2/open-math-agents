import OMAReductions.R_oeis_a066881_R1
import Mathlib

/-! Split at the least positive m. -/

namespace OMA.R_oeis_a066881_R1_H1_R1

open ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, m ≤ 5 → 1 ≤ m → m = 1 → ∃ k : ℕ, 1 ≤ k ∧ sigma 1 (Nat.totient k) = m * sigma 1 k
def H2 : Prop := ∀ m : ℕ, m ≤ 5 → 1 ≤ m → m ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ sigma 1 (Nat.totient k) = m * sigma 1 k
theorem main : H1 → H2 → OMA.R_oeis_a066881_R1.H1 := by
  intro h1 h2 m h5 h1m
  by_cases h : m = 1
  · exact h1 m h5 h1m h
  · exact h2 m h5 h1m h
end OMA.R_oeis_a066881_R1_H1_R1

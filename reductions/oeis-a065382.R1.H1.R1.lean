import OMAReductions.R_oeis_a065382_R1
import Mathlib

/-! Split at the least n. -/

namespace OMA.R_oeis_a065382_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 250 → n = 1 → ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 250 → n ≠ 1 → ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2
theorem main : H1 → H2 → OMA.R_oeis_a065382_R1.H1 := by
  intro h1 h2 n hn h250
  by_cases h : n = 1
  · exact h1 n hn h250 h
  · exact h2 n hn h250 h
end OMA.R_oeis_a065382_R1_H1_R1

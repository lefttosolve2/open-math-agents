import OMAReductions.R_oeis_a391563_R1
import Mathlib

/-! Split at the least n in the window. -/

namespace OMA.R_oeis_a391563_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 12 ≤ n → n = 12 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 12 ≤ n → n ≠ 12 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n
theorem main : H1 → H2 → OMA.R_oeis_a391563_R1.H1 := by
  intro hA hB n h300 h12
  by_cases h : n = 12
  · exact hA n h300 h12 h
  · exact hB n h300 h12 h
end OMA.R_oeis_a391563_R1_H1_R1

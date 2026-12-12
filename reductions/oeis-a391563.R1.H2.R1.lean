import OMAReductions.R_oeis_a391563_R1
import Mathlib

/-! Split the tail at its first value. -/

namespace OMA.R_oeis_a391563_R1_H2_R1

open OMA.S_oeis_a391563

def H1 : Prop := ∀ n : ℕ, 300 < n → 12 ≤ n → n = 301 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n
def H2 : Prop := ∀ n : ℕ, 300 < n → 12 ≤ n → n ≠ 301 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n
theorem main : H1 → H2 → OMA.R_oeis_a391563_R1.H2 := by
  intro hA hB n h300 h12
  by_cases h : n = 301
  · exact hA n h300 h12 h
  · exact hB n h300 h12 h
end OMA.R_oeis_a391563_R1_H2_R1

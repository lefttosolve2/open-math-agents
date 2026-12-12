import OMAReductions.R_oeis_a387043_R1
import Mathlib

/-! Split at the least n above 12. -/

namespace OMA.R_oeis_a387043_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 12 < n → n = 13 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
        2 * n = p + OMA.S_oeis_a387043.prime k + OMA.S_oeis_a387043.prime (k + 1) + OMA.S_oeis_a387043.prime (k + 2)
def H2 : Prop := ∀ n : ℕ, 12 < n → n ≠ 13 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
        2 * n = p + OMA.S_oeis_a387043.prime k + OMA.S_oeis_a387043.prime (k + 1) + OMA.S_oeis_a387043.prime (k + 2)
theorem main : H1 → H2 → OMA.R_oeis_a387043_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 13
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a387043_R1_H1_R1

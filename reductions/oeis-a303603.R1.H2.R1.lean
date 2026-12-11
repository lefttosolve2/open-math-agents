import OMAReductions.R_oeis_a303603_R1
import Mathlib

/-! Split the tail of Goldbach's range at its first value. -/

namespace OMA.R_oeis_a303603_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 300 < n → 4 ≤ n → n = 301 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n
def H2 : Prop := ∀ n : ℕ, 300 < n → 4 ≤ n → n ≠ 301 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n
theorem main : H1 → H2 → OMA.R_oeis_a303603_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases h : n = 301
  · exact h1 n hn h4 h
  · exact h2 n hn h4 h
end OMA.R_oeis_a303603_R1_H2_R1

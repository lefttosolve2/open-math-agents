import OMAReductions.R_oeis_a323016_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a323016_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 4 ≤ n → n = 4 → ∃ p q r s : ℕ,
        p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
          24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2
def H2 : Prop := ∀ n : ℕ, n ≤ 200 → 4 ≤ n → n ≠ 4 → ∃ p q r s : ℕ,
        p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
          24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a323016_R1.H1 := by
  intro hA hB n h200 h4
  by_cases h : n = 4
  · exact hA n h200 h4 h
  · exact hB n h200 h4 h
end OMA.R_oeis_a323016_R1_H1_R1

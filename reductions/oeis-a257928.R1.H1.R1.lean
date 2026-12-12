import OMAReductions.R_oeis_a257928_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a257928_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
        Nat.primeCounting (p * n) = Nat.primeCounting (q * n) * Nat.primeCounting (r * n)
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
        Nat.primeCounting (p * n) = Nat.primeCounting (q * n) * Nat.primeCounting (r * n)
theorem main : H1 → H2 → OMA.R_oeis_a257928_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a257928_R1_H1_R1

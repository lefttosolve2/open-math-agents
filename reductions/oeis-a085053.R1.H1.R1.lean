import OMAReductions.R_oeis_a085053_R1
import Mathlib
namespace OMA.R_oeis_a085053_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → n = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → n ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)
theorem main : H1 → H2 → OMA.R_oeis_a085053_R1.H1 := by
  intro h1 h2 n hn h1000
  by_cases h : n = 1
  · exact h1 n hn h1000 h
  · exact h2 n hn h1000 h
end OMA.R_oeis_a085053_R1_H1_R1

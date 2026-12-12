import OMAReductions.R_oeis_a092950_R1
import Mathlib

/-! Split at the least n in the range. -/

namespace OMA.R_oeis_a092950_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → n = 2 → ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (OMA.S_oeis_a092950.seqVal n j)
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → n ≠ 2 → ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (OMA.S_oeis_a092950.seqVal n j)
theorem main : H1 → H2 → OMA.R_oeis_a092950_R1.H1 := by
  intro h1 h2 n h300 h2n
  by_cases h : n = 2
  · exact h1 n h300 h2n h
  · exact h2 n h300 h2n h
end OMA.R_oeis_a092950_R1_H1_R1

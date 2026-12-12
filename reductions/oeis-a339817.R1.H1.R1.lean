import OMAReductions.R_oeis_a339817_R1
import Mathlib

/-! Split at the least non-squarefree n above 1. -/

namespace OMA.R_oeis_a339817_R1_H1_R1

def H1 : Prop := ∀ n y : ℕ, 1 < n → ¬ Squarefree n → n = 4 → y * Nat.totient n ≠ n - 1
def H2 : Prop := ∀ n y : ℕ, 1 < n → ¬ Squarefree n → n ≠ 4 → y * Nat.totient n ≠ n - 1
theorem main : H1 → H2 → OMA.R_oeis_a339817_R1.H1 := by
  intro h1 h2 n y hn hns
  by_cases h : n = 4
  · exact h1 n y hn hns h
  · exact h2 n y hn hns h
end OMA.R_oeis_a339817_R1_H1_R1

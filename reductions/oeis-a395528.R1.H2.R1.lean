import OMAReductions.R_oeis_a395528_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a395528_R1_H2_R1

open OMA.S_oeis_a395528

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → ∑ k ∈ Finset.Icc 1 (Nat.sqrt (n - 1) + 1), T n k = Nat.card (UnlabeledTree n)
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∑ k ∈ Finset.Icc 1 (Nat.sqrt (n - 1) + 1), T n k = Nat.card (UnlabeledTree n)
theorem main : H1 → H2 → OMA.R_oeis_a395528_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a395528_R1_H2_R1

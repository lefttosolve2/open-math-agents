import OMAReductions.R_oeis_a399793_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a399793_R1_H1_R1

open OMA.S_oeis_a399793

def H1 : Prop := ∀ n : ℕ, 13 ≤ n → n = 13 → (if n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then n / 2 else n / 2 - 1) ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ Bad s ∧ s.card = k}
def H2 : Prop := ∀ n : ℕ, 13 ≤ n → n ≠ 13 → (if n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then n / 2 else n / 2 - 1) ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ Bad s ∧ s.card = k}
theorem main : H1 → H2 → OMA.R_oeis_a399793_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 13
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a399793_R1_H1_R1

import OMAReductions.R_oeis_a051756_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a051756_R1_H2_R1

open OMA.S_oeis_a051756

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 →
        ∀ k ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card = k},
          k ≤ 2 * ((6 * n - 2) / 5)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 →
        ∀ k ∈ {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card = k},
          k ≤ 2 * ((6 * n - 2) / 5)
theorem main : H1 → H2 → OMA.R_oeis_a051756_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 2
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a051756_R1_H2_R1

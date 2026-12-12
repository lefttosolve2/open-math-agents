import OMAReductions.R_oeis_a332710_R1
import Mathlib

/-! Split at the least n at or above 3. -/

namespace OMA.R_oeis_a332710_R1_H1_R1

open OMA.S_oeis_a332710

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n = 3 → (b n) ∈ {v : ℤ | ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ v = (T n k : ℤ)}
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 3 → (b n) ∈ {v : ℤ | ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ v = (T n k : ℤ)}
theorem main : H1 → H2 → OMA.R_oeis_a332710_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 3
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a332710_R1_H1_R1

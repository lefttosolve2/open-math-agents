import OMAReductions.R_oeis_a076874_R1
import Mathlib

/-! Split at the least n at or above 7. -/

namespace OMA.R_oeis_a076874_R1_H1_R1

open OMA.S_oeis_a076874

def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n = 7 → (score n) ∈
    {k : ℕ | ∃ p : List Pt, p.length = n+1 ∧ Walk p ∧ Trapped p ∧ two p = k}
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n ≠ 7 → (score n) ∈
    {k : ℕ | ∃ p : List Pt, p.length = n+1 ∧ Walk p ∧ Trapped p ∧ two p = k}
theorem main : H1 → H2 → OMA.R_oeis_a076874_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 7
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a076874_R1_H1_R1

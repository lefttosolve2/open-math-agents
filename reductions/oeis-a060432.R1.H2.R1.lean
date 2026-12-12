import OMAReductions.R_oeis_a060432_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a060432_R1_H2_R1

open OMA.S_oeis_a060432

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → ∀ D ∈ {D : ℕ | ∃ S : Finset ℤ, S.card = n + 1 ∧ admissible S ∧ diameter S = D}, a n ≤ D
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∀ D ∈ {D : ℕ | ∃ S : Finset ℤ, S.card = n + 1 ∧ admissible S ∧ diameter S = D}, a n ≤ D
theorem main : H1 → H2 → OMA.R_oeis_a060432_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a060432_R1_H2_R1

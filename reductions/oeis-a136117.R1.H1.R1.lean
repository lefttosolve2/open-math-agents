import OMAReductions.R_oeis_a136117_R1
import Mathlib

/-! Split at the least N in the window. -/

namespace OMA.R_oeis_a136117_R1_H1_R1

def H1 : Prop := ∀ N : ℕ, 33066 < N → N ≤ 33366 → N = 33067 → ∃ a b c : ℕ, N = OMA.S_oeis_a136117.pentagonal a + OMA.S_oeis_a136117.pentagonal b + OMA.S_oeis_a136117.pentagonal c
def H2 : Prop := ∀ N : ℕ, 33066 < N → N ≤ 33366 → N ≠ 33067 → ∃ a b c : ℕ, N = OMA.S_oeis_a136117.pentagonal a + OMA.S_oeis_a136117.pentagonal b + OMA.S_oeis_a136117.pentagonal c
theorem main : H1 → H2 → OMA.R_oeis_a136117_R1.H1 := by
  intro hA hB N h1 h2
  by_cases h : N = 33067
  · exact hA N h1 h2 h
  · exact hB N h1 h2 h
end OMA.R_oeis_a136117_R1_H1_R1

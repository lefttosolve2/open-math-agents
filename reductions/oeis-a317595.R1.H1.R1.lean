import OMAReductions.R_oeis_a317595_R1
import Mathlib
namespace OMA.R_oeis_a317595_R1_H1_R1
open OMA.S_oeis_a317595
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → n = 2 → DefinedAt n
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → n ≠ 2 → DefinedAt n
theorem main : H1 → H2 → OMA.R_oeis_a317595_R1.H1 := by
  intro h1 h2 n hu h2n
  by_cases h : n = 2
  · exact h1 n hu h2n h
  · exact h2 n hu h2n h
end OMA.R_oeis_a317595_R1_H1_R1

import OMAReductions.R_oeis_a282172_R1
import Mathlib
namespace OMA.R_oeis_a282172_R1_H1_R1
open OMA.S_oeis_a282172
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → n = 0 → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → n ≠ 0 → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e
theorem main : H1 → H2 → OMA.R_oeis_a282172_R1.H1 := by
  intro h1 h2 n h300
  by_cases h : n = 0
  · exact h1 n h300 h
  · exact h2 n h300 h
end OMA.R_oeis_a282172_R1_H1_R1

import OMAReductions.R_oeis_a351927_R1
import Mathlib
namespace OMA.R_oeis_a351927_R1_H1_R1
open OMA.S_oeis_a351927
def H1 : Prop := ∀ n : ℕ, n ≤ 55 → 15 < n → n = 16 → 0 ∈ Nat.digits 3 (2 ^ n)
def H2 : Prop := ∀ n : ℕ, n ≤ 55 → 15 < n → n ≠ 16 → 0 ∈ Nat.digits 3 (2 ^ n)
theorem main : H1 → H2 → OMA.R_oeis_a351927_R1.H1 := by
  intro h1 h2 n h55 h15
  by_cases h : n = 16
  · exact h1 n h55 h15 h
  · exact h2 n h55 h15 h
end OMA.R_oeis_a351927_R1_H1_R1

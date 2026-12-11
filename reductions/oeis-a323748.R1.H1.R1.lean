import OMAReductions.R_oeis_a323748_R1
import Mathlib
namespace OMA.R_oeis_a323748_R1_H1_R1
open OMA.S_oeis_a323748
def H1 : Prop := ∀ x y m : ℕ, 2 ≤ m → m = 2 → x ^ 2 + 1 = y ^ m → x = 0
def H2 : Prop := ∀ x y m : ℕ, 2 ≤ m → m ≠ 2 → x ^ 2 + 1 = y ^ m → x = 0
theorem main : H1 → H2 → OMA.R_oeis_a323748_R1.H1 := by
  intro h1 h2 x y m hm2
  by_cases h : m = 2
  · exact h1 x y m hm2 h
  · exact h2 x y m hm2 h
end OMA.R_oeis_a323748_R1_H1_R1

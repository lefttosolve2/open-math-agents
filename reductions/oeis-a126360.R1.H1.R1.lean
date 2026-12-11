import OMAReductions.R_oeis_a126360_R1
import Mathlib
namespace OMA.R_oeis_a126360_R1_H1_R1

open OMA.S_oeis_a126360
open Finset Matrix PowerSeries

def H1 : Prop := ∀ n : ℕ, 3 < n → n = 4 → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)
def H2 : Prop := ∀ n : ℕ, 3 < n → n ≠ 4 → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)
theorem main : H1 → H2 → OMA.R_oeis_a126360_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 4
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a126360_R1_H1_R1

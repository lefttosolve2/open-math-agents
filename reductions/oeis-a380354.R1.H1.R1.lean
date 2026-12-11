import OMAReductions.R_oeis_a380354_R1
import Mathlib
namespace OMA.R_oeis_a380354_R1_H1_R1
open OMA.S_oeis_a380354
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → a n ∈ ({1, 2, 4, 6, 8, 12, 16, 20, 18, 40, 72, 96, 64, 48, 42} : Finset ℕ)
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → a n ∈ ({1, 2, 4, 6, 8, 12, 16, 20, 18, 40, 72, 96, 64, 48, 42} : Finset ℕ)
theorem main : H1 → H2 → OMA.R_oeis_a380354_R1.H1 := by
  intro h1 h2 n hn1
  by_cases h : n = 1
  · exact h1 n hn1 h
  · exact h2 n hn1 h
end OMA.R_oeis_a380354_R1_H1_R1

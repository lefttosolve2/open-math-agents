import OMAReductions.R_oeis_a127977_R1
import Mathlib
namespace OMA.R_oeis_a127977_R1_H2_R1
open OMA.S_oeis_a127977
def H1 : Prop := ∀ n : ℕ, 40 < n → n ≠ 5 → n ≠ 6 → n = 41 → evilPrimeCount n ≤ odiousPrimeCount n
def H2 : Prop := ∀ n : ℕ, 40 < n → n ≠ 5 → n ≠ 6 → n ≠ 41 → evilPrimeCount n ≤ odiousPrimeCount n
theorem main : H1 → H2 → OMA.R_oeis_a127977_R1.H2 := by
  intro h1 h2 n h40 h5 h6
  by_cases h : n = 41
  · exact h1 n h40 h5 h6 h
  · exact h2 n h40 h5 h6 h
end OMA.R_oeis_a127977_R1_H2_R1

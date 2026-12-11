import OMAReductions.R_oeis_a327234_R1
import Mathlib
namespace OMA.R_oeis_a327234_R1_H1_R1
open OMA.S_oeis_a327234
def H1 : Prop := ∀ n : ℕ, 1 < n → n = 2 → (bii (completeGraph n)) ∈ {m : ℕ | cutConnectivity (setSystem m) = n}
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 2 → (bii (completeGraph n)) ∈ {m : ℕ | cutConnectivity (setSystem m) = n}
theorem main : H1 → H2 → OMA.R_oeis_a327234_R1.H1 := by
  intro h1 h2 n h1n
  by_cases h : n = 2
  · exact h1 n h1n h
  · exact h2 n h1n h
end OMA.R_oeis_a327234_R1_H1_R1

import OMAReductions.R_oeis_a066888_R1
import Mathlib
namespace OMA.R_oeis_a066888_R1_H1_R1
open OMA.S_oeis_a066888
def H1 : Prop := ∀ n : ℕ, n ≤ 40 → n = 1 → (0 < n → 0 < a n)
def H2 : Prop := ∀ n : ℕ, n ≤ 40 → n ≠ 1 → (0 < n → 0 < a n)
theorem main : H1 → H2 → OMA.R_oeis_a066888_R1.H1 := by
  intro h1 h2 n h40
  by_cases h : n = 1
  · exact h1 n h40 h
  · exact h2 n h40 h
end OMA.R_oeis_a066888_R1_H1_R1

import OMAReductions.R_oeis_a183556_R1
import Mathlib
namespace OMA.R_oeis_a183556_R1_H2_R1
open OMA.S_oeis_a183556
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → IsLeast {m : ℕ | a179319 m = -((2 * n : ℕ) : ℤ)} (a059973 (4 * n) - 1)
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → IsLeast {m : ℕ | a179319 m = -((2 * n : ℕ) : ℤ)} (a059973 (4 * n) - 1)
theorem main : H1 → H2 → OMA.R_oeis_a183556_R1.H2 := by
  intro h1 h2 n hn1
  by_cases h : n = 1
  · exact h1 n hn1 h
  · exact h2 n hn1 h
end OMA.R_oeis_a183556_R1_H2_R1

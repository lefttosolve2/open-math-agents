import OMAReductions.R_oeis_a061358_R1
import Mathlib
namespace OMA.R_oeis_a061358_R1_H1_R1

open OMA.S_oeis_a061358

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 → n = 2 → 0 < a (2 * n)
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 → n ≠ 2 → 0 < a (2 * n)
theorem main : H1 → H2 → OMA.R_oeis_a061358_R1.H1 := by
  intro h1 h2 n hn h300
  by_cases h : n = 2
  · exact h1 n hn h300 h
  · exact h2 n hn h300 h
end OMA.R_oeis_a061358_R1_H1_R1

import OMAReductions.R_OeisA108301_conjecture_R1
import Mathlib

namespace OMA.R_OeisA108301_conjecture_R1_H2_R1

open OeisA108301

def H1 : Prop := ∀ n > 11, n = 12 → 2 ≤ a n
def H2 : Prop := ∀ n > 11, n ≠ 12 → 2 ≤ a n
theorem main : H1 → H2 → OMA.R_OeisA108301_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 12
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA108301_conjecture_R1_H2_R1

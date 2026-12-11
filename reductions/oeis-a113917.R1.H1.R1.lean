import OMAReductions.R_oeis_a113917_R1
import Mathlib

/-! Split at the least positive k. -/

namespace OMA.R_oeis_a113917_R1_H1_R1

open OMA.S_oeis_a113917

def H1 : Prop := ∀ k : ℕ, 0 < k → k = 1 → ∃ m : ℕ, IsGreatest {y | Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y} m
def H2 : Prop := ∀ k : ℕ, 0 < k → k ≠ 1 → ∃ m : ℕ, IsGreatest {y | Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y} m
theorem main : H1 → H2 → OMA.R_oeis_a113917_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : k = 1
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a113917_R1_H1_R1

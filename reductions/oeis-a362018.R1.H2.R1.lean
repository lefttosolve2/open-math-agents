import OMAReductions.R_oeis_a362018_R1
import Mathlib
namespace OMA.R_oeis_a362018_R1_H2_R1
open OMA.S_oeis_a362018
def H1 : Prop := ∀ k : ℕ, 327 < k → k = 328 → ¬ IsTerm k
def H2 : Prop := ∀ k : ℕ, 327 < k → k ≠ 328 → ¬ IsTerm k
theorem main : H1 → H2 → OMA.R_oeis_a362018_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 328
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a362018_R1_H2_R1

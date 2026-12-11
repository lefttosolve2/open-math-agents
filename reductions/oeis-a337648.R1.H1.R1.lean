import OMAReductions.R_oeis_a337648_R1
import Mathlib
namespace OMA.R_oeis_a337648_R1_H1_R1

open OMA.S_oeis_a337648

def H1 : Prop := ∀ p : ℕ, p.Prime → 367 < p → p = 373 → InA337648 p
def H2 : Prop := ∀ p : ℕ, p.Prime → 367 < p → p ≠ 373 → InA337648 p
theorem main : H1 → H2 → OMA.R_oeis_a337648_R1.H1 := by
  intro h1 h2 p hp h367
  by_cases h : p = 373
  · exact h1 p hp h367 h
  · exact h2 p hp h367 h
end OMA.R_oeis_a337648_R1_H1_R1

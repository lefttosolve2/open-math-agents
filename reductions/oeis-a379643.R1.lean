import OMAStatements.S_oeis_a379643
import Mathlib

/-!
Reduction of oeis-a379643: split the no-negative-y-axis claim by residue of p mod 4.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a379643_R1

open OMA.S_oeis_a379643

def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ ((position p).1 = 0 ∧ (position p).2 < 0)

def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 ≠ 1 → ¬ ((position p).1 = 0 ∧ (position p).2 < 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379643.main := by
  intro h1 h2 p hp
  by_cases h : p % 4 = 1
  · exact h1 p hp h
  · exact h2 p hp h

end OMA.R_oeis_a379643_R1

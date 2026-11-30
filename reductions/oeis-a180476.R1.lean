import OMAStatements.S_oeis_a180476
import Mathlib

/-!
Reduction of oeis-a180476: split the quintuple-prime claim by residue of p mod 6.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a180476_R1

open OMA.S_oeis_a180476

def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p % 6 = 1 → ∃ k : ℕ, 0 < k ∧ Good p k

def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p % 6 ≠ 1 → ∃ k : ℕ, 0 < k ∧ Good p k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180476.main := by
  intro h1 h2 p hp hp3
  by_cases h : p % 6 = 1
  · exact h1 p hp hp3 h
  · exact h2 p hp hp3 h

end OMA.R_oeis_a180476_R1

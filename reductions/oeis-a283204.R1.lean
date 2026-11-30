import OMAStatements.S_oeis_a283204
import Mathlib

/-!
Reduction of oeis-a283204: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a283204_R1

open OMA.S_oeis_a283204

def H1 : Prop := ∀ n : ℕ, Even n → ∃ u v : ℕ, InSeq u ∧ InSeq v ∧ n = u + v

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ u v : ℕ, InSeq u ∧ InSeq v ∧ n = u + v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283204.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a283204_R1

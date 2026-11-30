import OMAStatements.S_oeis_a355144
import Mathlib

/-!
Reduction of oeis-a355144: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a355144_R1

open OMA.S_oeis_a355144

def H1 : Prop := ∀ n : ℕ, Even n → ∀ z : ℂ, Polynomial.aeval z (P n) = 0 → z.im = 0

def H2 : Prop := ∀ n : ℕ, Odd n → ∀ z : ℂ, Polynomial.aeval z (P n) = 0 → z.im = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355144.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a355144_R1

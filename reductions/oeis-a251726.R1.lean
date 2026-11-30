import OMAStatements.S_oeis_a251726
import Mathlib

/-!
Reduction of oeis-a251726: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a251726_R1

open OMA.S_oeis_a251726

def H1 : Prop := ∀ n : ℕ, Even n → InSeq n → InSeq (A003961 n)

def H2 : Prop := ∀ n : ℕ, Odd n → InSeq n → InSeq (A003961 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251726.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a251726_R1

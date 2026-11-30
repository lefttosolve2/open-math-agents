import OMAStatements.S_oeis_a351627
import Mathlib

/-!
Reduction of oeis-a351627: split primality of a(n) by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a351627_R1

open OMA.S_oeis_a351627

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → Nat.Prime (a n)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → Nat.Prime (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351627.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a351627_R1

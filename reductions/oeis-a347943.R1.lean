import OMAStatements.S_oeis_a347943
import Mathlib

/-!
Reduction of oeis-a347943: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a347943_R1

open OMA.S_oeis_a347943

def H1 : Prop := ∀ n : ℕ, 29696 < n → Even n → a n ∈ ({0, 1, 2, 4, 6} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, 29696 < n → Odd n → a n ∈ ({0, 1, 2, 4, 6} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347943.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a347943_R1

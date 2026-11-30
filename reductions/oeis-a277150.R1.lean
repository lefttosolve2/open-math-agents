import OMAStatements.S_oeis_a277150
import Mathlib

/-!
Reduction of oeis-a277150: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a277150_R1

open OMA.S_oeis_a277150

def H1 : Prop := ∀ n : ℕ, Even n → a (41190 * n + 41201) = a n + 3

def H2 : Prop := ∀ n : ℕ, Odd n → a (41190 * n + 41201) = a n + 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277150.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a277150_R1

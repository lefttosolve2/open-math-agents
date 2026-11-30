import OMAStatements.S_oeis_a347755
import Mathlib

/-!
Reduction of oeis-a347755: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a347755_R1

open OMA.S_oeis_a347755

def H1 : Prop := ∀ n : ℕ, Even n → a n = 1 ∨ (a n).Prime

def H2 : Prop := ∀ n : ℕ, Odd n → a n = 1 ∨ (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347755.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a347755_R1

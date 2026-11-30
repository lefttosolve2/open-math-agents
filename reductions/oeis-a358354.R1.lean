import OMAStatements.S_oeis_a358354
import Mathlib

/-!
Reduction of oeis-a358354: split squarefree claim for n > 60 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a358354_R1

open OMA.S_oeis_a358354

def H1 : Prop := ∀ n : ℕ, 60 < n → Even n → Squarefree (a n)

def H2 : Prop := ∀ n : ℕ, 60 < n → Odd n → Squarefree (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358354.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a358354_R1

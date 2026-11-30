import OMAStatements.S_oeis_a213325
import Mathlib

/-!
Reduction of oeis-a213325: split a(n) > 0 for n > 8 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a213325_R1

open OMA.S_oeis_a213325

def H1 : Prop := ∀ n : ℕ, 8 < n → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 8 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213325.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a213325_R1

import OMAStatements.S_oeis_a222580
import Mathlib

/-!
Reduction of oeis-a222580: split a(n) > 0 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a222580_R1

open OMA.S_oeis_a222580

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222580.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a222580_R1

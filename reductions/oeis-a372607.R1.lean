import OMAStatements.S_oeis_a372607
import Mathlib

/-!
Reduction of oeis-a372607: split the ludic-term claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a372607_R1

open OMA.S_oeis_a372607

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → IsLudic (a n)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → IsLudic (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372607.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a372607_R1

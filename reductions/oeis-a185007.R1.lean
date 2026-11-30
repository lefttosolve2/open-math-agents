import OMAStatements.S_oeis_a185007
import Mathlib

/-!
Reduction of oeis-a185007: split a(n) ≤ R(3n) by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a185007_R1

open OMA.S_oeis_a185007

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a n ≤ ramanujan (3 * n)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a n ≤ ramanujan (3 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185007.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a185007_R1

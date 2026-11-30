import OMAStatements.S_oeis_a087599
import Mathlib

/-!
Reduction of oeis-a087599: split positivity of a(n) by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087599_R1

open OMA.S_oeis_a087599

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a n ≠ 0

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087599.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a087599_R1

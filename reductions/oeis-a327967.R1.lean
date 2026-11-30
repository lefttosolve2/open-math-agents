import OMAStatements.S_oeis_a327967
import Mathlib

/-!
Reduction of oeis-a327967: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a327967_R1

open OMA.S_oeis_a327967

def H1 : Prop := ∀ n : ℕ, Even n → IsLeast {k : ℕ | stoppingTime k = (n : ℤ)} (Nat.nth IsRecord n)

def H2 : Prop := ∀ n : ℕ, Odd n → IsLeast {k : ℕ | stoppingTime k = (n : ℤ)} (Nat.nth IsRecord n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327967.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a327967_R1

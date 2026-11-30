import OMAStatements.S_oeis_a130633
import Mathlib

/-!
Reduction of oeis-a130633: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a130633_R1

open OMA.S_oeis_a130633

def H1 : Prop := ∀ n : ℕ, 15 < n → Even n → 1 < persistence (Nat.fib n)

def H2 : Prop := ∀ n : ℕ, 15 < n → Odd n → 1 < persistence (Nat.fib n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130633.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a130633_R1

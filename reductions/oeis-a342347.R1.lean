import OMAStatements.S_oeis_a342347
import Mathlib

/-!
Reduction of oeis-a342347: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a342347_R1

open OMA.S_oeis_a342347

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → Even n → a n = 196930692 * ((10 ^ (2 ^ (n - 3)) - 1) / 9)

def H2 : Prop := ∀ n : ℕ, 6 ≤ n → Odd n → a n = 196930692 * ((10 ^ (2 ^ (n - 3)) - 1) / 9)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342347.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a342347_R1

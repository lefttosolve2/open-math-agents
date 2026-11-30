import OMAStatements.S_oeis_a052999
import Mathlib

/-!
Reduction of oeis-a052999: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a052999_R1

open OMA.S_oeis_a052999

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a052999.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a052999_R1

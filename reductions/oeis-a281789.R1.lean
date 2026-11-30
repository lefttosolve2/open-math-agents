import OMAStatements.S_oeis_a281789
import Mathlib

/-!
Reduction of oeis-a281789: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a281789_R1

open OMA.S_oeis_a281789

def H1 : Prop := ∀ n : ℕ, Even n → IsTerm n → (∃ m : ℕ, n = m ^ 2) → IsTerm (10000 * n)

def H2 : Prop := ∀ n : ℕ, Odd n → IsTerm n → (∃ m : ℕ, n = m ^ 2) → IsTerm (10000 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281789.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a281789_R1

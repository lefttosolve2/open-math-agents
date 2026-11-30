import OMAStatements.S_oeis_a397501
import Mathlib

/-!
Reduction of oeis-a397501: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a397501_R1

open OMA.S_oeis_a397501

def H1 : Prop := ∀ n : ℕ, Even n → Odd n → a n = 2 ^ ((n - 1) / 2) + 1 + A397551 n

def H2 : Prop := ∀ n : ℕ, Odd n → Odd n → a n = 2 ^ ((n - 1) / 2) + 1 + A397551 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397501.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a397501_R1

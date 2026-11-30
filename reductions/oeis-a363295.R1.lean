import OMAStatements.S_oeis_a363295
import Mathlib

/-!
Reduction of oeis-a363295: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a363295_R1

open OMA.S_oeis_a363295

def H1 : Prop := ∀ n : ℕ, Even n → IsUnitaryWeird n → n % 20 = 10

def H2 : Prop := ∀ n : ℕ, Odd n → IsUnitaryWeird n → n % 20 = 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363295.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a363295_R1

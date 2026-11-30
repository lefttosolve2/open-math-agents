import OMAStatements.S_oeis_a351376
import Mathlib

/-!
Reduction of oeis-a351376: split the cubic-minus-fifth representation by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a351376_R1

open OMA.S_oeis_a351376

def H1 : Prop := ∀ n : ℕ, Even n → ∃ m x y z : ℕ, z ≤ m ∧ n + z ^ 5 + m ^ 5 = x ^ 3 + y ^ 3

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ m x y z : ℕ, z ≤ m ∧ n + z ^ 5 + m ^ 5 = x ^ 3 + y ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351376.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a351376_R1

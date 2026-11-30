import OMAStatements.S_oeis_a351832
import Mathlib

/-!
Reduction of oeis-a351832: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a351832_R1

open OMA.S_oeis_a351832

def H1 : Prop := ∀ n : ℕ, Even n → ∃ m x y z : ℕ, z ≤ m ∧ n + z ^ 2 + m ^ 2 = x ^ 6 + y ^ 6

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ m x y z : ℕ, z ≤ m ∧ n + z ^ 2 + m ^ 2 = x ^ 6 + y ^ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351832.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a351832_R1

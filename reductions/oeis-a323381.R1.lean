import OMAStatements.S_oeis_a323381
import Mathlib

/-!
Reduction of oeis-a323381: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a323381_R1

open OMA.S_oeis_a323381

def H1 : Prop := ∀ n : ℕ, Even n → Odd n → ∃ x y z : ℤ, Q x y z = n

def H2 : Prop := ∀ n : ℕ, Odd n → Odd n → ∃ x y z : ℤ, Q x y z = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323381.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a323381_R1

import OMAStatements.S_oeis_a022552
import Mathlib

/-!
Reduction of oeis-a022552: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a022552_R1

open OMA.S_oeis_a022552

def H1 : Prop := ∀ n : ℕ, Even n → ∃ x y z : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 3 ∨ n = x ^ 2 + y ^ 2 + z ^ 3 + 2

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ x y z : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 3 ∨ n = x ^ 2 + y ^ 2 + z ^ 3 + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a022552.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a022552_R1

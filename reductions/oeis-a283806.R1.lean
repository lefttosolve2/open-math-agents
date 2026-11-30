import OMAStatements.S_oeis_a283806
import Mathlib

/-!
Reduction of oeis-a283806: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a283806_R1

open OMA.S_oeis_a283806

def H1 : Prop := ∀ n : ℕ, Even n → InA283806 n → ¬ InA101036 n

def H2 : Prop := ∀ n : ℕ, Odd n → InA283806 n → ¬ InA101036 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283806.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a283806_R1

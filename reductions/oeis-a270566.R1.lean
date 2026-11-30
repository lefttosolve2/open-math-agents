import OMAStatements.S_oeis_a270566
import Mathlib

/-!
Reduction of oeis-a270566: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a270566_R1

open OMA.S_oeis_a270566

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 24, 47, 63, 78, 79, 143, 153, 325, 494, 949, 1079, 3328, 4335, 5609, 7949, 7967,
      8888, 9665} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 24, 47, 63, 78, 79, 143, 153, 325, 494, 949, 1079, 3328, 4335, 5609, 7949, 7967,
      8888, 9665} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270566.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a270566_R1

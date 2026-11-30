import OMAStatements.S_oeis_a228615
import Mathlib

/-!
Reduction of oeis-a228615: split the nonzero-determinant claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a228615_R1

open OMA.S_oeis_a228615

def H1 : Prop := ∀ n : ℕ, 35 < n → Even n → a n ≠ 0

def H2 : Prop := ∀ n : ℕ, 35 < n → Odd n → a n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228615.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a228615_R1

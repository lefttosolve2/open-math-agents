import OMAStatements.S_oeis_a262395
import Mathlib

/-!
Reduction of oeis-a262395: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a262395_R1

open OMA.S_oeis_a262395

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → count n false ≤ count n true

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → count n false ≤ count n true

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262395.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a262395_R1

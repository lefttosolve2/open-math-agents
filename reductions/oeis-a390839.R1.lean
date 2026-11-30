import OMAStatements.S_oeis_a390839
import Mathlib

/-!
Reduction of oeis-a390839: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a390839_R1

open OMA.S_oeis_a390839

def H1 : Prop := ∀ n : ℕ, Even n → ∃ z : ℤ, primeGapProduct n = (z : ℚ)

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ z : ℤ, primeGapProduct n = (z : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390839.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a390839_R1

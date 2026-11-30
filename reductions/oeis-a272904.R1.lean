import OMAStatements.S_oeis_a272904
import Mathlib

/-!
Reduction of oeis-a272904: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a272904_R1

open OMA.S_oeis_a272904

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (col1 n : ℤ) = b n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (col1 n : ℤ) = b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272904.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a272904_R1

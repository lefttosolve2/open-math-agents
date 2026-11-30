import OMAStatements.S_oeis_a250205
import Mathlib

/-!
Reduction of oeis-a250205: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a250205_R1

open OMA.S_oeis_a250205

def H1 : Prop := ∀ n : ℕ, 0 < n → n < 84687 → n % 5 ≠ 1 → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 0 < n → n < 84687 → n % 5 ≠ 1 → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250205.main := by
  intro he ho n h0 h1 h2
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h2 h
  · exact ho n h0 h1 h2 h

end OMA.R_oeis_a250205_R1

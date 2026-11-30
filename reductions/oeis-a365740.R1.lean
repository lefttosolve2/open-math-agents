import OMAStatements.S_oeis_a365740
import Mathlib

/-!
Reduction of oeis-a365740: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a365740_R1

open OMA.S_oeis_a365740

def H1 : Prop := ∀ n : ℕ, 31957 ≤ n → Even n → a n + 2 < b n

def H2 : Prop := ∀ n : ℕ, 31957 ≤ n → Odd n → a n + 2 < b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365740.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a365740_R1

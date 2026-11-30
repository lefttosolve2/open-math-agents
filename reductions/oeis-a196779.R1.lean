import OMAStatements.S_oeis_a196779
import Mathlib

/-!
Reduction of oeis-a196779: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a196779_R1

open OMA.S_oeis_a196779

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → ∃ m : ℕ, Good n m

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → ∃ m : ℕ, Good n m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196779.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a196779_R1

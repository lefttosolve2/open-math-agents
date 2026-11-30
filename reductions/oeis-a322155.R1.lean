import OMAStatements.S_oeis_a322155
import Mathlib

/-!
Reduction of oeis-a322155: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a322155_R1

open OMA.S_oeis_a322155

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (a322155 n).isSome

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (a322155 n).isSome

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322155.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a322155_R1

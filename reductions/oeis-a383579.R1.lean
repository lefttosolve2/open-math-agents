import OMAStatements.S_oeis_a383579
import Mathlib

/-!
Reduction of oeis-a383579: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a383579_R1

open OMA.S_oeis_a383579

def H1 : Prop := ∀ n : ℕ, 5 < n → Even n → a n = (Finset.range n).sup fun m => (P n m).toNat

def H2 : Prop := ∀ n : ℕ, 5 < n → Odd n → a n = (Finset.range n).sup fun m => (P n m).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383579.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a383579_R1

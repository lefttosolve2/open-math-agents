import OMAStatements.S_oeis_a381616
import Mathlib

/-!
Reduction of oeis-a381616: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a381616_R1

open OMA.S_oeis_a381616

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ j : ℕ, 1 ≤ j ∧ IsRunStart n j

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ j : ℕ, 1 ≤ j ∧ IsRunStart n j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381616.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a381616_R1

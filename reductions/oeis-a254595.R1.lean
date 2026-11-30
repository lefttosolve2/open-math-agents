import OMAStatements.S_oeis_a254595
import Mathlib

/-!
Reduction of oeis-a254595: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a254595_R1

open OMA.S_oeis_a254595

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ m : ℕ, 0 < m ∧ ways m = n

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ m : ℕ, 0 < m ∧ ways m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254595.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a254595_R1

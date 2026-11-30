import OMAStatements.S_oeis_a240697
import Mathlib

/-!
Reduction of oeis-a240697: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a240697_R1

open OMA.S_oeis_a240697

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240697.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a240697_R1

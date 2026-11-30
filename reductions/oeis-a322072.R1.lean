import OMAStatements.S_oeis_a322072
import Mathlib

/-!
Reduction of oeis-a322072: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a322072_R1

open OMA.S_oeis_a322072

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (IsSquare (a (n + 1) - a n) ↔ n = 1 ∨ n = 5 ∨ n = 6)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (IsSquare (a (n + 1) - a n) ↔ n = 1 ∨ n = 5 ∨ n = 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322072.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a322072_R1

import OMAStatements.S_oeis_a347259
import Mathlib

/-!
Reduction of oeis-a347259: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a347259_R1

open OMA.S_oeis_a347259

def H1 : Prop := ∀ n : ℕ, n ≤ 2701 → Even n → (a n = 0 ↔ n = 41 ∨ n = 666 ∨ n = 1277 ∨ n = 2701)

def H2 : Prop := ∀ n : ℕ, n ≤ 2701 → Odd n → (a n = 0 ↔ n = 41 ∨ n = 666 ∨ n = 1277 ∨ n = 2701)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347259.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a347259_R1

import OMAStatements.S_oeis_a188342
import Mathlib

/-!
Reduction of oeis-a188342: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a188342_R1

open OMA.S_oeis_a188342

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Even n → Squarefree (a n)

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → Squarefree (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188342.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a188342_R1

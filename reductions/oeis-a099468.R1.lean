import OMAStatements.S_oeis_a099468
import Mathlib

/-!
Reduction of oeis-a099468: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a099468_R1

open OMA.S_oeis_a099468

def H1 : Prop := ∀ n : ℕ, Even n → Odd n → Good n → n ∈ terms

def H2 : Prop := ∀ n : ℕ, Odd n → Odd n → Good n → n ∈ terms

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099468.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a099468_R1

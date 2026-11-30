import OMAStatements.S_oeis_a309130
import Mathlib

/-!
Reduction of oeis-a309130: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a309130_R1

open OMA.S_oeis_a309130

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Even n → ¬ (A077586 n).Prime

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → ¬ (A077586 n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309130.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a309130_R1

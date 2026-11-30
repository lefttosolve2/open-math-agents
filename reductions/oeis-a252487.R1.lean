import OMAStatements.S_oeis_a252487
import Mathlib

/-!
Reduction of oeis-a252487: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a252487_R1

open OMA.S_oeis_a252487

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → a n ≤ a 2

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → a n ≤ a 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252487.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a252487_R1

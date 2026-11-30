import OMAStatements.S_oeis_a362450
import Mathlib

/-!
Reduction of oeis-a362450: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a362450_R1

open OMA.S_oeis_a362450

def H1 : Prop := ∀ n : ℕ, Even n → T n 0 ≤ 1

def H2 : Prop := ∀ n : ℕ, Odd n → T n 0 ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362450.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a362450_R1

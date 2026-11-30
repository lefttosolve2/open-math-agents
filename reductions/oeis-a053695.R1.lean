import OMAStatements.S_oeis_a053695
import Mathlib

/-!
Reduction of oeis-a053695: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a053695_R1

open OMA.S_oeis_a053695

def H1 : Prop := ∀ n : ℕ, Even n → recordGap (n + 1) ≤ 2 * recordGap n

def H2 : Prop := ∀ n : ℕ, Odd n → recordGap (n + 1) ≤ 2 * recordGap n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053695.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a053695_R1

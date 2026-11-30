import OMAStatements.S_oeis_a328029
import Mathlib

/-!
Reduction of oeis-a328029: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a328029_R1

open OMA.S_oeis_a328029

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ p : Equiv.Perm (Fin n), IsGreatest (latinDets n) (circ n p).det

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ p : Equiv.Perm (Fin n), IsGreatest (latinDets n) (circ n p).det

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328029.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a328029_R1

import OMAStatements.S_oeis_a322743
import Mathlib

/-!
Reduction of oeis-a322743: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a322743_R1

open OMA.S_oeis_a322743

def H1 : Prop := ∀ n : ℕ, 7 < n → Even n → ∀ m : ℕ, IsLeast {x : ℕ | Good n x} m → m % 10 = 5

def H2 : Prop := ∀ n : ℕ, 7 < n → Odd n → ∀ m : ℕ, IsLeast {x : ℕ | Good n x} m → m % 10 = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322743.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a322743_R1

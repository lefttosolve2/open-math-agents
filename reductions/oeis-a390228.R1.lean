import OMAStatements.S_oeis_a390228
import Mathlib

/-!
Reduction of oeis-a390228: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a390228_R1

open OMA.S_oeis_a390228

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → ∃ m : ℕ, IsLeast {d : ℕ | Discriminates n d} m ∧ m.Prime

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → ∃ m : ℕ, IsLeast {d : ℕ | Discriminates n d} m ∧ m.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390228.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a390228_R1

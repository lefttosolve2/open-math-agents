import OMAStatements.S_oeis_a392667
import Mathlib

/-!
Reduction of oeis-a392667: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a392667_R1

open OMA.S_oeis_a392667

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 37 → Even n → ∃ m : ℕ, IsLeast {d : ℕ | Separates n d} m ∧ m.Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 37 → Odd n → ∃ m : ℕ, IsLeast {d : ℕ | Separates n d} m ∧ m.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392667.main := by
  intro he ho n h0 h1 h2
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h2 h
  · exact ho n h0 h1 h2 h

end OMA.R_oeis_a392667_R1

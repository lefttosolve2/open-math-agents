import OMAStatements.S_oeis_a281189
import Mathlib

/-!
Reduction of oeis-a281189: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a281189_R1

open OMA.S_oeis_a281189

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, 1 < m ∧ ¬ m.Prime ∧ SameDigits (2 * n) m

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, 1 < m ∧ ¬ m.Prime ∧ SameDigits (2 * n) m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281189.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a281189_R1

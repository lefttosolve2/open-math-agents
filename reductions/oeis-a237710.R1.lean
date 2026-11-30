import OMAStatements.S_oeis_a237710
import Mathlib

/-!
Reduction of oeis-a237710: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a237710_R1

open OMA.S_oeis_a237710

def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237710.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a237710_R1

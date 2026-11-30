import OMAStatements.S_oeis_a259789
import Mathlib

/-!
Reduction of oeis-a259789: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a259789_R1

open OMA.S_oeis_a259789

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, 1 < k ∧ IsSquare (Nat.primeCounting k * Nat.primeCounting (k * n))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ, 1 < k ∧ IsSquare (Nat.primeCounting k * Nat.primeCounting (k * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259789.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a259789_R1

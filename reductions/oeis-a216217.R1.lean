import OMAStatements.S_oeis_a216217
import Mathlib

/-!
Reduction of oeis-a216217: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a216217_R1

open OMA.S_oeis_a216217

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216217.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a216217_R1

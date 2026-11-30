import OMAStatements.S_oeis_a303434
import Mathlib

/-!
Reduction of oeis-a303434: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a303434_R1

open OMA.S_oeis_a303434

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303434.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a303434_R1

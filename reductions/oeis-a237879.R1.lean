import OMAStatements.S_oeis_a237879
import Mathlib

/-!
Reduction of oeis-a237879: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a237879_R1

open OMA.S_oeis_a237879

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ IsSquare (tw (k * n))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ IsSquare (tw (k * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237879.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a237879_R1

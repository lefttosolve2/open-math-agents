import OMAStatements.S_oeis_a250201
import Mathlib

/-!
Reduction of oeis-a250201: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a250201_R1

open OMA.S_oeis_a250201

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ b : ℕ, 2 ≤ b ∧ Prime (homCyclotomic n b (b - 1 : ℕ))

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ b : ℕ, 2 ≤ b ∧ Prime (homCyclotomic n b (b - 1 : ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250201.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a250201_R1

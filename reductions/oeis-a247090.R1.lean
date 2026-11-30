import OMAStatements.S_oeis_a247090
import Mathlib

/-!
Reduction of oeis-a247090: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a247090_R1

open OMA.S_oeis_a247090

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N < j → A n j = 1 ∨ (A n j).Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N < j → A n j = 1 ∨ (A n j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247090.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a247090_R1

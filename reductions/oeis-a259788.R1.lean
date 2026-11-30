import OMAStatements.S_oeis_a259788
import Mathlib

/-!
Reduction of oeis-a259788: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a259788_R1

open OMA.S_oeis_a259788

def H1 : Prop := ∀ n : ℕ, 24 ≤ n → Even n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

def H2 : Prop := ∀ n : ℕ, 24 ≤ n → Odd n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259788.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a259788_R1

import OMAStatements.S_oeis_a320572
import Mathlib

/-!
Reduction of oeis-a320572: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a320572_R1

open OMA.S_oeis_a320572

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a n ≤ 15 ∧ (a n = 15 ↔ ∃ k : ℕ, n = 2 * 10 ^ k)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a n ≤ 15 ∧ (a n = 15 ↔ ∃ k : ℕ, n = 2 * 10 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320572.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a320572_R1

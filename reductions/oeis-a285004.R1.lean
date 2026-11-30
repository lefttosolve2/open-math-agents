import OMAStatements.S_oeis_a285004
import Mathlib

/-!
Reduction of oeis-a285004: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a285004_R1

open OMA.S_oeis_a285004

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285004.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a285004_R1

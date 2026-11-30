import OMAStatements.S_oeis_a191837
import Mathlib

/-!
Reduction of oeis-a191837: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a191837_R1

open OMA.S_oeis_a191837

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → NotSumTwoPrimes (a n - 1) ∧ NotDiffTwoPrimes (a n + 1)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → NotSumTwoPrimes (a n - 1) ∧ NotDiffTwoPrimes (a n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191837.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a191837_R1

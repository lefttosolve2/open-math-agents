import OMAStatements.S_oeis_a346275
import Mathlib

/-!
Reduction of oeis-a346275: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a346275_R1

open OMA.S_oeis_a346275

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346275.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a346275_R1

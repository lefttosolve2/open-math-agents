import OMAStatements.S_oeis_a391038
import Mathlib

/-!
Reduction of oeis-a391038: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a391038_R1

open OMA.S_oeis_a391038

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391038.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a391038_R1

import OMAStatements.S_oeis_a055234
import Mathlib

/-!
Reduction of oeis-a055234: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a055234_R1

open OMA.S_oeis_a055234

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ x : ℕ, 0 < x ∧ ∑ d ∈ x.divisors, d = n * Nat.totient x

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ x : ℕ, 0 < x ∧ ∑ d ∈ x.divisors, d = n * Nat.totient x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055234.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a055234_R1

import OMAStatements.S_oeis_a330078
import Mathlib

/-!
Reduction of oeis-a330078: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a330078_R1

open OMA.S_oeis_a330078

def H1 : Prop := ∀ n : ℕ, 5040 < n → Even n → H n < ((n.divisors.card : ℕ) : ℚ)

def H2 : Prop := ∀ n : ℕ, 5040 < n → Odd n → H n < ((n.divisors.card : ℕ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330078.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a330078_R1

import OMAStatements.S_oeis_a113459
import Mathlib

/-!
Reduction of oeis-a113459: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a113459_R1

open OMA.S_oeis_a113459

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → a n = leastPrimeGe n

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → a n = leastPrimeGe n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113459.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a113459_R1

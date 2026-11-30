import OMAStatements.S_oeis_a262750
import Mathlib

/-!
Reduction of oeis-a262750: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a262750_R1

open OMA.S_oeis_a262750

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (a n ^ 2 ≤ n ↔ n ∉ ({3, 8, 13, 32} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (a n ^ 2 ≤ n ↔ n ∉ ({3, 8, 13, 32} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262750.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a262750_R1

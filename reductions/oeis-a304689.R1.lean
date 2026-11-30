import OMAStatements.S_oeis_a304689
import Mathlib

/-!
Reduction of oeis-a304689: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a304689_R1

open OMA.S_oeis_a304689

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → 0 < a n ∧ (a n = 1 → n ∈ ({1, 10, 90, 66690, 67452, 22756020} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({1, 10, 90, 66690, 67452, 22756020} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304689.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a304689_R1

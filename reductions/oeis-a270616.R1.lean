import OMAStatements.S_oeis_a270616
import Mathlib

/-!
Reduction of oeis-a270616: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a270616_R1

open OMA.S_oeis_a270616

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 8, 29, 34, 5949, 10913} : Finset ℕ)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 8, 29, 34, 5949, 10913} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270616.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a270616_R1

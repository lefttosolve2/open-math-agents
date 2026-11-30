import OMAStatements.S_oeis_a271106
import Mathlib

/-!
Reduction of oeis-a271106: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a271106_R1

open OMA.S_oeis_a271106

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → 0 < a n ∧ (a n = 1 → n ∈ ({2, 3, 4, 6, 9, 13, 16, 20, 21, 24, 25, 44, 50, 51, 65, 84, 189, 290, 484, 616, 664,
      680, 917, 1501, 1639, 3013} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({2, 3, 4, 6, 9, 13, 16, 20, 21, 24, 25, 44, 50, 51, 65, 84, 189, 290, 484, 616, 664,
      680, 917, 1501, 1639, 3013} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271106.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a271106_R1

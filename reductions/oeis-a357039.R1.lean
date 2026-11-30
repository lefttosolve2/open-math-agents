import OMAStatements.S_oeis_a357039
import Mathlib

/-!
Reduction of oeis-a357039: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a357039_R1

open OMA.S_oeis_a357039

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ x : ℕ, ad x = 2 * n

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ x : ℕ, ad x = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357039.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a357039_R1

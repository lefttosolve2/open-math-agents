import OMAStatements.S_oeis_a375286
import Mathlib

/-!
Reduction of oeis-a375286: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a375286_R1

open OMA.S_oeis_a375286

def H1 : Prop := ∀ n : ℕ, 3078 ≤ n → Even n → |a n| < (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 3078 ≤ n → Odd n → |a n| < (n : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375286.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a375286_R1

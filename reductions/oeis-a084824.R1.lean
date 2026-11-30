import OMAStatements.S_oeis_a084824
import Mathlib

/-!
Reduction of oeis-a084824: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a084824_R1

open OMA.S_oeis_a084824

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 34 → Even n → a n = data.getD (n - 1) 0

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 34 → Odd n → a n = data.getD (n - 1) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084824.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a084824_R1

import OMAStatements.S_oeis_a090906
import Mathlib

/-!
Reduction of oeis-a090906: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a090906_R1

open OMA.S_oeis_a090906

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Even n → (rows (n - 1)).2 = 2 * maxPrime (n - 2)

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → (rows (n - 1)).2 = 2 * maxPrime (n - 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090906.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a090906_R1

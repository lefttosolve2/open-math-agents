import OMAStatements.S_oeis_a277879
import Mathlib

/-!
Reduction of oeis-a277879: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a277879_R1

open OMA.S_oeis_a277879

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ r q : ℕ, Rep (prime n) r q

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ r q : ℕ, Rep (prime n) r q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277879.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a277879_R1

import OMAStatements.S_oeis_a175799
import Mathlib

/-!
Reduction of oeis-a175799: split separability of P(n) by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a175799_R1

open OMA.S_oeis_a175799

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (P n).Separable

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (P n).Separable

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175799.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a175799_R1

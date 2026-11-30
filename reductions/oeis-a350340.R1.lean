import OMAStatements.S_oeis_a350340
import Mathlib

/-!
Reduction of oeis-a350340: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a350340_R1

open OMA.S_oeis_a350340

def H1 : Prop := ∀ n : ℕ, Even n → Nat.minFac (a n) ≤ Nat.minFac (a (n + 1))

def H2 : Prop := ∀ n : ℕ, Odd n → Nat.minFac (a n) ≤ Nat.minFac (a (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350340.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a350340_R1

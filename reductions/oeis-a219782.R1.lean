import OMAStatements.S_oeis_a219782
import Mathlib

/-!
Reduction of oeis-a219782: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a219782_R1

open OMA.S_oeis_a219782

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → n ∉ ({1, 8, 10, 18, 20, 41, 46, 58, 78, 116, 440} : Finset ℕ) → 0 < a n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → n ∉ ({1, 8, 10, 18, 20, 41, 46, 58, 78, 116, 440} : Finset ℕ) → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219782.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a219782_R1

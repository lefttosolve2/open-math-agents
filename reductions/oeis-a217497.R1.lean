import OMAStatements.S_oeis_a217497
import Mathlib

/-!
Reduction of oeis-a217497: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a217497_R1

open OMA.S_oeis_a217497

def H1 : Prop := ∀ n : ℕ, Even n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop := ∀ n : ℕ, Odd n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217497.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a217497_R1

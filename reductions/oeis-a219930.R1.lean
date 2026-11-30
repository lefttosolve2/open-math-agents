import OMAStatements.S_oeis_a219930
import Mathlib

/-!
Reduction of oeis-a219930: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a219930_R1

open OMA.S_oeis_a219930

def H1 : Prop := ∀ n : ℕ, Even n → IsTerm n → {m : ℕ | IsTerm m ∧ n ∣ m}.Infinite

def H2 : Prop := ∀ n : ℕ, Odd n → IsTerm n → {m : ℕ | IsTerm m ∧ n ∣ m}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219930.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a219930_R1

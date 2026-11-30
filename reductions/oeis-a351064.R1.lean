import OMAStatements.S_oeis_a351064
import Mathlib

/-!
Reduction of oeis-a351064: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a351064_R1

open OMA.S_oeis_a351064

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ((HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m) ↔
      n ∈ ({15, 23, 55, 62, 71} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ((HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m) ↔
      n ∈ ({15, 23, 55, 62, 71} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351064.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a351064_R1

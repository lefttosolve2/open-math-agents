import OMAStatements.S_oeis_a351327
import Mathlib

/-!
Reduction of oeis-a351327: split the ≤3-iteration claim by parity of the term.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a351327_R1

open OMA.S_oeis_a351327

def H1 : Prop := ∀ k : ℕ, Even k → IsTerm k → f^[3] k = 1

def H2 : Prop := ∀ k : ℕ, Odd k → IsTerm k → f^[3] k = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351327.main := by
  intro he ho k hk
  rcases Nat.even_or_odd k with h | h
  · exact he k h hk
  · exact ho k h hk

end OMA.R_oeis_a351327_R1

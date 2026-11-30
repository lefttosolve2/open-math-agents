import OMAStatements.S_oeis_a364131
import Mathlib

/-!
Reduction of oeis-a364131: split the square-or-two characterization by parity of k.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a364131_R1

open OMA.S_oeis_a364131

def H1 : Prop := ∀ k : ℕ, Even k → InSeq k → k = 2 ∨ IsSquare k

def H2 : Prop := ∀ k : ℕ, Odd k → InSeq k → k = 2 ∨ IsSquare k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364131.main := by
  intro he ho k hk
  rcases Nat.even_or_odd k with h | h
  · exact he k h hk
  · exact ho k h hk

end OMA.R_oeis_a364131_R1

import OMAStatements.S_oeis_a360589
import Mathlib

/-!
Reduction of oeis-a360589: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a360589_R1

open OMA.S_oeis_a360589

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → InA364702 (a n)

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → InA364702 (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360589.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a360589_R1

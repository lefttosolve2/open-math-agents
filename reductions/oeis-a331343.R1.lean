import OMAStatements.S_oeis_a331343
import Mathlib

/-!
Reduction of oeis-a331343: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a331343_R1

open OMA.S_oeis_a331343

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → n ^ 3 ∣ a n → n.Prime

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → n ^ 3 ∣ a n → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331343.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a331343_R1

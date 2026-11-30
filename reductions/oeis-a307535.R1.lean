import OMAStatements.S_oeis_a307535
import Mathlib

/-!
Reduction of oeis-a307535: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a307535_R1

open OMA.S_oeis_a307535

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → 2 ^ (2 ^ n) + a n * 2 ^ n + 1 = b n

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → 2 ^ (2 ^ n) + a n * 2 ^ n + 1 = b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307535.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a307535_R1

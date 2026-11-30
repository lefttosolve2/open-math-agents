import OMAStatements.S_oeis_a284849
import Mathlib

/-!
Reduction of oeis-a284849: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a284849_R1

open OMA.S_oeis_a284849

def H1 : Prop := ∀ n : ℕ, 63 < n → Even n → a n = if n % 4 = 1 then 3 else 4

def H2 : Prop := ∀ n : ℕ, 63 < n → Odd n → a n = if n % 4 = 1 then 3 else 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284849.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a284849_R1

import OMAStatements.S_oeis_a227938
import Mathlib

/-!
Reduction of oeis-a227938: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a227938_R1

open OMA.S_oeis_a227938

def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → Nat.nth InA227938 (n - 1) < 2 * n

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → Nat.nth InA227938 (n - 1) < 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227938.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a227938_R1

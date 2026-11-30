import OMAStatements.S_oeis_a228616
import Mathlib

/-!
Reduction of oeis-a228616: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a228616_R1

open OMA.S_oeis_a228616

def H1 : Prop := ∀ n : ℕ, 7 < n → Even n → (primeMatrix n).det ≠ 0

def H2 : Prop := ∀ n : ℕ, 7 < n → Odd n → (primeMatrix n).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228616.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a228616_R1

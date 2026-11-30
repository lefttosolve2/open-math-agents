import OMAStatements.S_oeis_a228559
import Mathlib

/-!
Reduction of oeis-a228559: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a228559_R1

open OMA.S_oeis_a228559

def H1 : Prop := ∀ n : ℕ, 55 < n → n % 6 ≠ 5 → Even n → (M n).det ≠ 0

def H2 : Prop := ∀ n : ℕ, 55 < n → n % 6 ≠ 5 → Odd n → (M n).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228559.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a228559_R1

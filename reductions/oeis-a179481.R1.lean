import OMAStatements.S_oeis_a179481
import Mathlib

/-!
Reduction of oeis-a179481: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a179481_R1

open OMA.S_oeis_a179481

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (∀ j : ℕ, 2 ≤ j → j < n → per j < per n) → (2 * n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → (∀ j : ℕ, 2 ≤ j → j < n → per j < per n) → (2 * n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179481.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a179481_R1

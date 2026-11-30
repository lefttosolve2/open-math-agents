import OMAStatements.S_oeis_a002620
import Mathlib

/-!
Reduction of oeis-a002620: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a002620_R1

open OMA.S_oeis_a002620

def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → ∃ p : ℕ, p.Prime ∧ a n < p ∧ p < a (n + 1)

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → ∃ p : ℕ, p.Prime ∧ a n < p ∧ p < a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002620.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a002620_R1

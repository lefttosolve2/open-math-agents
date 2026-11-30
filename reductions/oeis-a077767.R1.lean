import OMAStatements.S_oeis_a077767
import Mathlib

/-!
Reduction of oeis-a077767: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a077767_R1

open OMA.S_oeis_a077767

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077767.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a077767_R1

import OMAStatements.S_oeis_a306225
import Mathlib

/-!
Reduction of oeis-a306225: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a306225_R1

open OMA.S_oeis_a306225

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
    (n : ℤ) = w + x ^ 5 + pen y + pen z

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
    (n : ℤ) = w + x ^ 5 + pen y + pen z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306225.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a306225_R1

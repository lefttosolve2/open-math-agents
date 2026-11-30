import OMAStatements.S_oeis_a111183
import Mathlib

/-!
Reduction of oeis-a111183: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a111183_R1

open OMA.S_oeis_a111183

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ x : ℕ, 1 ≤ x ∧ g (x + 1) - g x = n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ x : ℕ, 1 ≤ x ∧ g (x + 1) - g x = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111183.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a111183_R1

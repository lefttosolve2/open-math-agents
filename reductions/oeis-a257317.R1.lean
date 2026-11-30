import OMAStatements.S_oeis_a257317
import Mathlib

/-!
Reduction of oeis-a257317: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a257317_R1

open OMA.S_oeis_a257317

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257317.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a257317_R1

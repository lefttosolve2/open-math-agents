import OMAStatements.S_oeis_a078563
import Mathlib

/-!
Reduction of oeis-a078563: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a078563_R1

open OMA.S_oeis_a078563

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, 2 ≤ k ∧ g k = n * g (k - 1)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, 2 ≤ k ∧ g k = n * g (k - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078563.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a078563_R1

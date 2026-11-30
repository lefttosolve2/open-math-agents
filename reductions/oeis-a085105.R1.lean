import OMAStatements.S_oeis_a085105
import Mathlib

/-!
Reduction of oeis-a085105: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a085105_R1

open OMA.S_oeis_a085105

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 3 → Even n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ Nat.Prime (psum n j)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 3 → Odd n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ Nat.Prime (psum n j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085105.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a085105_R1

import OMAStatements.S_oeis_a247975
import Mathlib

/-!
Reduction of oeis-a247975: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a247975_R1

open OMA.S_oeis_a247975

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, 0 < m ∧ m + n ∣ prime m ^ 2 + prime n ^ 2

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, 0 < m ∧ m + n ∣ prime m ^ 2 + prime n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247975.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a247975_R1

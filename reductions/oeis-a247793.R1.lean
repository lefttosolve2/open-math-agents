import OMAStatements.S_oeis_a247793
import Mathlib

/-!
Reduction of oeis-a247793: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a247793_R1

open OMA.S_oeis_a247793

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) ∣ prime m + prime n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) ∣ prime m + prime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247793.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a247793_R1

import OMAStatements.S_oeis_a248142
import Mathlib

/-!
Reduction of oeis-a248142: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a248142_R1

open OMA.S_oeis_a248142

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ m : ℕ, 0 < m ∧ m + n ∣ A m + A n

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ m : ℕ, 0 < m ∧ m + n ∣ A m + A n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248142.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a248142_R1

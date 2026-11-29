import OMAStatements.S_oeis_a323832
import Mathlib

/-!
Reduction of oeis-a323832.R2: split digit-run deletion dynamics by parity.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a323832_R2

open OMA.S_oeis_a323832

/-- Even starts. -/
def H1 : Prop := ∀ n : ℕ, Even n → ∃ t : ℕ,
    Nat.iterate step t n = 0 ∨ Nat.iterate step t n = 1 ∨ Nat.iterate step t n = 5

/-- Odd starts. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ∃ t : ℕ,
    Nat.iterate step t n = 0 ∨ Nat.iterate step t n = 1 ∨ Nat.iterate step t n = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323832.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a323832_R2

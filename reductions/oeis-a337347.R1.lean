import OMAStatements.S_oeis_a337347
import Mathlib

/-!
Reduction of oeis-a337347: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a337347_R1

open OMA.S_oeis_a337347

def H1 : Prop := ∀ n : ℕ, Even n → ∃ v : ℕ, a n = some v

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ v : ℕ, a n = some v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337347.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a337347_R1

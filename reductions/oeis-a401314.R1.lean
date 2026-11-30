import OMAStatements.S_oeis_a401314
import Mathlib

/-!
Reduction of oeis-a401314: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a401314_R1

open OMA.S_oeis_a401314

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, step^[k] (2 * n) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401314.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a401314_R1

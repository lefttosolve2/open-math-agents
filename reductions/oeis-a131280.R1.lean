import OMAStatements.S_oeis_a131280
import Mathlib

/-!
Reduction of oeis-a131280: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a131280_R1

open OMA.S_oeis_a131280

def H1 : Prop := ∀ n : ℕ, Even n → ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ x : Fin 7 → ℕ, ∑ i, x i * (2 * x i ^ 2 + 1) / 3 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131280.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a131280_R1

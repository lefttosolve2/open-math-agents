import OMAStatements.S_oeis_a230107
import Mathlib

/-!
Reduction of oeis-a230107: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a230107_R1

open OMA.S_oeis_a230107

def H1 : Prop := ∀ n : ℕ, Even n → n = 0 ∨
    ∃ c ∈ ({1, 3, 9} : Finset ℕ), ∃ i j : ℕ, step^[i] n = step^[j] c

def H2 : Prop := ∀ n : ℕ, Odd n → n = 0 ∨
    ∃ c ∈ ({1, 3, 9} : Finset ℕ), ∃ i j : ℕ, step^[i] n = step^[j] c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230107.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a230107_R1

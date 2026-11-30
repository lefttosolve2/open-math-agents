import OMAStatements.S_oeis_a349942
import Mathlib

/-!
Reduction of oeis-a349942: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a349942_R1

open OMA.S_oeis_a349942

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n = 0 ∨
      (∃ k m : ℕ, m ∈ ({7, 8, 23, 44, 47} : Finset ℕ) ∧ n = 16 ^ k * m))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n = 0 ∨
      (∃ k m : ℕ, m ∈ ({7, 8, 23, 44, 47} : Finset ℕ) ∧ n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349942.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a349942_R1

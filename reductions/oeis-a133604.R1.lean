import OMAStatements.S_oeis_a133604
import Mathlib

/-!
Reduction of oeis-a133604: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a133604_R1

open OMA.S_oeis_a133604

def H1 : Prop := ∀ n : ℕ, Even n → InSeq n → (∃ m : ℕ, InMC m ∧ n = 2 * m) → n ∈ ({2, 4, 8} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, Odd n → InSeq n → (∃ m : ℕ, InMC m ∧ n = 2 * m) → n ∈ ({2, 4, 8} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133604.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a133604_R1

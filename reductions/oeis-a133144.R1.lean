import OMAStatements.S_oeis_a133144
import Mathlib

/-!
Reduction of oeis-a133144: split powerback termination by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a133144_R1

open OMA.S_oeis_a133144

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, powerback (powerback^[k] n) = powerback^[k] n ∨
      powerback^[k] n = 175 ∨ powerback^[k] n = 78125

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, powerback (powerback^[k] n) = powerback^[k] n ∨
      powerback^[k] n = 175 ∨ powerback^[k] n = 78125

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133144.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a133144_R1

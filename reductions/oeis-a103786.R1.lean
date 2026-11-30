import OMAStatements.S_oeis_a103786
import Mathlib

/-!
Reduction of oeis-a103786: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a103786_R1

open OMA.S_oeis_a103786

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, k < 2 ^ n ∧
    Nat.Prime (primorial' n / A019565 k + A019565 k)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, k < 2 ^ n ∧
    Nat.Prime (primorial' n / A019565 k + A019565 k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103786.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a103786_R1

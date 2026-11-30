import OMAStatements.S_oeis_a239884
import Mathlib

/-!
Reduction of oeis-a239884: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a239884_R1

open OMA.S_oeis_a239884

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
    IsSquare (Nat.primeCounting (Nat.primeCounting (k * n)))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
    IsSquare (Nat.primeCounting (Nat.primeCounting (k * n)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239884.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a239884_R1

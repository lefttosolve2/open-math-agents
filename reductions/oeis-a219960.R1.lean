import OMAStatements.S_oeis_a219960
import Mathlib

/-!
Reduction of oeis-a219960: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a219960_R1

open OMA.S_oeis_a219960

def H1 : Prop := ∀ n : ℕ, Even n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219960.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a219960_R1

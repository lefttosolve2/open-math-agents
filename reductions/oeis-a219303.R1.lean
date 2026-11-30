import OMAStatements.S_oeis_a219303
import Mathlib

/-!
Reduction of oeis-a219303: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a219303_R1

open OMA.S_oeis_a219303

def H1 : Prop := ∀ n : ℕ, Even n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219303.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a219303_R1

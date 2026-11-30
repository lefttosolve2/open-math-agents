import OMAStatements.S_oeis_a241786
import Mathlib

/-!
Reduction of oeis-a241786: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a241786_R1

open OMA.S_oeis_a241786

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 1 ≤ k ∧ nbev (2 * k).factorial = n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ nbev (2 * k).factorial = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241786.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a241786_R1

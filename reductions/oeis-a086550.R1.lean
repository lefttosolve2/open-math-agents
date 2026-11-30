import OMAStatements.S_oeis_a086550
import Mathlib

/-!
Reduction of oeis-a086550: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a086550_R1

open OMA.S_oeis_a086550

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086550.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a086550_R1

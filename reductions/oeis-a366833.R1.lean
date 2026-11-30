import OMAStatements.S_oeis_a366833
import Mathlib

/-!
Reduction of oeis-a366833: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a366833_R1

open OMA.S_oeis_a366833

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → Set.ncard {q : ℕ | IsPrimePow q ∧ Nat.primeCounting q = n} ∈ ({1, 2, 3} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → Set.ncard {q : ℕ | IsPrimePow q ∧ Nat.primeCounting q = n} ∈ ({1, 2, 3} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366833.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a366833_R1

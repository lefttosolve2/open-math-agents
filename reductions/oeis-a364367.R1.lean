import OMAStatements.S_oeis_a364367
import Mathlib

/-!
Reduction of oeis-a364367: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a364367_R1

open OMA.S_oeis_a364367

def H1 : Prop := ∀ n : ℕ, Even n → Set.ncard {S : Fin n → ℕ | IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S} = A004148 n

def H2 : Prop := ∀ n : ℕ, Odd n → Set.ncard {S : Fin n → ℕ | IsFibonaccian 3 n S ∧ IsBallotAdmissible 3 n S} = A004148 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364367.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a364367_R1

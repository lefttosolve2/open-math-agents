import OMAStatements.S_oeis_a174221
import Mathlib

/-!
Reduction of oeis-a174221: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a174221_R1

open OMA.S_oeis_a174221

def H1 : Prop := ∀ n : ℕ, Even n → ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174221.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a174221_R1

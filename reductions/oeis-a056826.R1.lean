import OMAStatements.S_oeis_a056826
import Mathlib

/-!
Reduction of oeis-a056826: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a056826_R1

open OMA.S_oeis_a056826

def H1 : Prop := ∀ n : ℕ, Even n → (b n).Prime → (((b n) ^ (b n) + 1) / (b n + 1)).Prime

def H2 : Prop := ∀ n : ℕ, Odd n → (b n).Prime → (((b n) ^ (b n) + 1) / (b n + 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a056826.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a056826_R1

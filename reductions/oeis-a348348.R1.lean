import OMAStatements.S_oeis_a348348
import Mathlib

/-!
Reduction of oeis-a348348: split Qualifies existence by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a348348_R1

open OMA.S_oeis_a348348

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k, Qualifies n k
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k, Qualifies n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348348.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a348348_R1

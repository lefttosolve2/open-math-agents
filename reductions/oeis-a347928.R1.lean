import OMAStatements.S_oeis_a347928
import Mathlib

/-!
Reduction of oeis-a347928: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a347928_R1

open OMA.S_oeis_a347928

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (P n).content = (2 : ℤ) ^ (popcount n - 1)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (P n).content = (2 : ℤ) ^ (popcount n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347928.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a347928_R1

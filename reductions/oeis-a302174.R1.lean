import OMAStatements.S_oeis_a302174
import Mathlib

/-!
Reduction of oeis-a302174: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a302174_R1

open OMA.S_oeis_a302174

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → a n = if n % 2 = 1 then 2 ^ ((n + 1) ^ 2 / 2)
          else 2 ^ (n * (n + 1) / 2) * 3 ^ (n + 2)

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → a n = if n % 2 = 1 then 2 ^ ((n + 1) ^ 2 / 2)
          else 2 ^ (n * (n + 1) / 2) * 3 ^ (n + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302174.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a302174_R1

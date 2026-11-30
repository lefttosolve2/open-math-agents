import OMAStatements.S_oeis_a137248
import Mathlib

/-!
Reduction of oeis-a137248: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a137248_R1

open OMA.S_oeis_a137248

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → 0 < a n → ∀ d ∈ Nat.digits 10 (a n), d = 2 ∨ d = 3 ∨ d = 4

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → 0 < a n → ∀ d ∈ Nat.digits 10 (a n), d = 2 ∨ d = 3 ∨ d = 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137248.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a137248_R1

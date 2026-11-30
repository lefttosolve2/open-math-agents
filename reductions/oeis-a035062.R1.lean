import OMAStatements.S_oeis_a035062
import Mathlib

/-!
Reduction of oeis-a035062: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a035062_R1

open OMA.S_oeis_a035062

def H1 : Prop := ∀ n : ℕ, 71 < n → Even n → 7 ∈ Nat.digits 10 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 71 < n → Odd n → 7 ∈ Nat.digits 10 (2 ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035062.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a035062_R1

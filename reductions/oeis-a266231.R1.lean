import OMAStatements.S_oeis_a266231
import Mathlib

/-!
Reduction of oeis-a266231: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a266231_R1

open OMA.S_oeis_a266231

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = n + y ^ 3 + z ^ 3

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = n + y ^ 3 + z ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266231.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a266231_R1

import OMAStatements.S_oeis_a301579
import Mathlib

/-!
Reduction of oeis-a301579: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a301579_R1

open OMA.S_oeis_a301579

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ∃ (k : ℕ) (x y : ℤ), (n : ℤ) ^ 2 - 3 * 2 ^ k = x ^ 2 + 2 * y ^ 2

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∃ (k : ℕ) (x y : ℤ), (n : ℤ) ^ 2 - 3 * 2 ^ k = x ^ 2 + 2 * y ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301579.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a301579_R1

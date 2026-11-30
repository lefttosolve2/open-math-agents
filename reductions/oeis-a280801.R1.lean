import OMAStatements.S_oeis_a280801
import Mathlib

/-!
Reduction of oeis-a280801: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a280801_R1

open OMA.S_oeis_a280801

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280801.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a280801_R1

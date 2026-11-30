import OMAStatements.S_oeis_a307764
import Mathlib

/-!
Reduction of oeis-a307764: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a307764_R1

open OMA.S_oeis_a307764

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a (3 * n - 2) = 25 * 10 ^ (n + 1) ∧ a (3 * n - 1) = 36 * 10 ^ (n + 1) ∧
      a (3 * n) = 96 * 10 ^ (n + 1)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a (3 * n - 2) = 25 * 10 ^ (n + 1) ∧ a (3 * n - 1) = 36 * 10 ^ (n + 1) ∧
      a (3 * n) = 96 * 10 ^ (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307764.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a307764_R1

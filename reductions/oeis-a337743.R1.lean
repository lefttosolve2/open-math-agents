import OMAStatements.S_oeis_a337743
import Mathlib

/-!
Reduction of oeis-a337743: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a337743_R1

open OMA.S_oeis_a337743

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (¬ ∃ k m : ℕ, n = 4 ^ k * (4 * m + 3)) → (¬ ∃ k : ℕ, n = 2 ^ (4 * k + 3) * 101) → ∃ x y z w a : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y = 4 ^ a

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (¬ ∃ k m : ℕ, n = 4 ^ k * (4 * m + 3)) → (¬ ∃ k : ℕ, n = 2 ^ (4 * k + 3) * 101) → ∃ x y z w a : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y = 4 ^ a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337743.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a337743_R1

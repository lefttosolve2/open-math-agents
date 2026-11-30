import OMAStatements.S_oeis_a323742
import Mathlib

/-!
Reduction of oeis-a323742: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a323742_R1

open OMA.S_oeis_a323742

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ¬ ∃ m b : ℕ, 2 ≤ b ∧
    ∀ i < 3, IsPalindromeWithDigits (b + i) (2 * n + 1) m

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → ¬ ∃ m b : ℕ, 2 ≤ b ∧
    ∀ i < 3, IsPalindromeWithDigits (b + i) (2 * n + 1) m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323742.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a323742_R1

import OMAStatements.S_oeis_a368640
import Mathlib

/-!
Reduction of oeis-a368640: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a368640_R1

open OMA.S_oeis_a368640

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ,
    gap k = 2 * n ∧ (k = 0 ∨ gap (k - 1) ≠ 2 * n) ∧ gap (k + 1) ≠ 2 * n

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ,
    gap k = 2 * n ∧ (k = 0 ∨ gap (k - 1) ≠ 2 * n) ∧ gap (k + 1) ≠ 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368640.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a368640_R1

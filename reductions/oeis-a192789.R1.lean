import OMAStatements.S_oeis_a192789
import Mathlib

/-!
Reduction of oeis-a192789: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a192789_R1

open OMA.S_oeis_a192789

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192789.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a192789_R1

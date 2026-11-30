import OMAStatements.S_oeis_a389517
import Mathlib

/-!
Reduction of oeis-a389517: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a389517_R1

open OMA.S_oeis_a389517

def H1 : Prop := ∀ n : ℕ, 3286 < n → Even n → ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
    2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

def H2 : Prop := ∀ n : ℕ, 3286 < n → Odd n → ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
    2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389517.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a389517_R1

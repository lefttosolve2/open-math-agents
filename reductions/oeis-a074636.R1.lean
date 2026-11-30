import OMAStatements.S_oeis_a074636
import Mathlib

/-!
Reduction of oeis-a074636: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a074636_R1

open OMA.S_oeis_a074636

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, 1 ≤ k ∧ b n k = 0

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ b n k = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074636.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a074636_R1

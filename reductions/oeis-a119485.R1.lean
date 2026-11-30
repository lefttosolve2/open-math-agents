import OMAStatements.S_oeis_a119485
import Mathlib

/-!
Reduction of oeis-a119485: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a119485_R1

open OMA.S_oeis_a119485

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (Good n ↔ (∃ e : ℕ, n = 2 ^ e) ∨ n.Prime ∨ (Even n ∧ (n / 2).Prime))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (Good n ↔ (∃ e : ℕ, n = 2 ^ e) ∨ n.Prime ∨ (Even n ∧ (n / 2).Prime))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119485.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a119485_R1

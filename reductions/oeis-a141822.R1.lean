import OMAStatements.S_oeis_a141822
import Mathlib

/-!
Reduction of oeis-a141822: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a141822_R1

open OMA.S_oeis_a141822

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141822.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a141822_R1

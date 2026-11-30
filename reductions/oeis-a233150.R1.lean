import OMAStatements.S_oeis_a233150
import Mathlib

/-!
Reduction of oeis-a233150: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a233150_R1

open OMA.S_oeis_a233150

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ((∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (2 ^ k + prime m).Prime) ↔
      (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 7))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ((∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (2 ^ k + prime m).Prime) ↔
      (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 7))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233150.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a233150_R1

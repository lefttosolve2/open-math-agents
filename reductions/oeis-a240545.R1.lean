import OMAStatements.S_oeis_a240545
import Mathlib

/-!
Reduction of oeis-a240545: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a240545_R1

open OMA.S_oeis_a240545

def H1 : Prop := ∀ n : ℕ, 7 < n → Even n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + p k).Prime

def H2 : Prop := ∀ n : ℕ, 7 < n → Odd n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + p k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240545.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a240545_R1

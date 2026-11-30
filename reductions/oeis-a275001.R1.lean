import OMAStatements.S_oeis_a275001
import Mathlib

/-!
Reduction of oeis-a275001: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a275001_R1

open OMA.S_oeis_a275001

def H1 : Prop := ∀ n : ℕ, 23 < n → Even n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ,
    (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 23 < n → Odd n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ,
    (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275001.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a275001_R1

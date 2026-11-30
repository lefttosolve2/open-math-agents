import OMAStatements.S_oeis_a321766
import Mathlib

/-!
Reduction of oeis-a321766: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a321766_R1

open OMA.S_oeis_a321766

def H1 : Prop := ∀ n : ℕ, 154 ≤ n → Even n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

def H2 : Prop := ∀ n : ℕ, 154 ≤ n → Odd n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321766.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a321766_R1

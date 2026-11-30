import OMAStatements.S_oeis_a257639
import Mathlib

/-!
Reduction of oeis-a257639: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a257639_R1

open OMA.S_oeis_a257639

def H1 : Prop := ∀ n : ℕ, 22 ≤ n → Even n → ∃ k : ℕ, ∀ j : ℕ, j ≠ k → Q n j < Q n k

def H2 : Prop := ∀ n : ℕ, 22 ≤ n → Odd n → ∃ k : ℕ, ∀ j : ℕ, j ≠ k → Q n j < Q n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257639.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a257639_R1

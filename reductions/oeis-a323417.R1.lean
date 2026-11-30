import OMAStatements.S_oeis_a323417
import Mathlib

/-!
Reduction of oeis-a323417: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a323417_R1

open OMA.S_oeis_a323417

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 0 < k ∧ traj n k = 0

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 0 < k ∧ traj n k = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323417.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a323417_R1

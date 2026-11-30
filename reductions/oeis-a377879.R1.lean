import OMAStatements.S_oeis_a377879
import Mathlib

/-!
Reduction of oeis-a377879: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a377879_R1

open OMA.S_oeis_a377879

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (deficiency n = 1 → ∃ k : ℕ, n = 2 ^ k) ∧ deficiency n ≠ -1

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (deficiency n = 1 → ∃ k : ℕ, n = 2 ^ k) ∧ deficiency n ≠ -1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377879.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a377879_R1

import OMAStatements.S_oeis_a386525
import Mathlib

/-!
Reduction of oeis-a386525: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a386525_R1

open OMA.S_oeis_a386525

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i + 1 < n → semi (k + i + 1) < semi (k + i)

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i + 1 < n → semi (k + i + 1) < semi (k + i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386525.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a386525_R1

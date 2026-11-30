import OMAStatements.S_oeis_a395284
import Mathlib

/-!
Reduction of oeis-a395284: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a395284_R1

open OMA.S_oeis_a395284

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, IsSemiprime m ∧ HasChainLength m n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, IsSemiprime m ∧ HasChainLength m n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395284.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a395284_R1

import OMAStatements.S_oeis_a212990
import Mathlib

/-!
Reduction of oeis-a212990: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a212990_R1

open OMA.S_oeis_a212990

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (∃ i, row n i 0 = 1) ∧ ∀ i, row n i 0 = 1 → ∀ i', i ≤ i' → row n i' 0 = 1

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → (∃ i, row n i 0 = 1) ∧ ∀ i, row n i 0 = 1 → ∀ i', i ≤ i' → row n i' 0 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212990.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a212990_R1

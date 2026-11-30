import OMAStatements.S_oeis_a164338
import Mathlib

/-!
Reduction of oeis-a164338: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a164338_R1

open OMA.S_oeis_a164338

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨
    (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨
    (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164338.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a164338_R1

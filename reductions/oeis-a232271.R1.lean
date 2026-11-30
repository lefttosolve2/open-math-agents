import OMAStatements.S_oeis_a232271
import Mathlib

/-!
Reduction of oeis-a232271: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a232271_R1

open OMA.S_oeis_a232271

def H1 : Prop := ∀ n : ℕ, 2 ^ 30 ≤ n → Even n → (n : ℤ) + stepVal n ≤ 0 ∨ 71 < (n : ℤ) + stepVal n

def H2 : Prop := ∀ n : ℕ, 2 ^ 30 ≤ n → Odd n → (n : ℤ) + stepVal n ≤ 0 ∨ 71 < (n : ℤ) + stepVal n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232271.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a232271_R1

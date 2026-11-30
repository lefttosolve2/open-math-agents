import OMAStatements.S_oeis_a331921
import Mathlib

/-!
Reduction of oeis-a331921: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a331921_R1

open OMA.S_oeis_a331921

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m r : ℕ, 0 < r ∧ Iso (tower n (m + r)) (tower n m)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m r : ℕ, 0 < r ∧ Iso (tower n (m + r)) (tower n m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331921.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a331921_R1

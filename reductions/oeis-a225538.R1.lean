import OMAStatements.S_oeis_a225538
import Mathlib

/-!
Reduction of oeis-a225538: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a225538_R1

open OMA.S_oeis_a225538

def H1 : Prop := ∀ n : ℕ, n ≤ 3983 → Even n → (a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)

def H2 : Prop := ∀ n : ℕ, n ≤ 3983 → Odd n → (a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225538.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a225538_R1

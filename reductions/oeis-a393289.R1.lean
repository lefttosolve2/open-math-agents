import OMAStatements.S_oeis_a393289
import Mathlib

/-!
Reduction of oeis-a393289: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a393289_R1

open OMA.S_oeis_a393289

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → Even n → (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → Odd n → (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393289.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a393289_R1

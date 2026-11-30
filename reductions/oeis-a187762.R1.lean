import OMAStatements.S_oeis_a187762
import Mathlib

/-!
Reduction of oeis-a187762: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a187762_R1

open OMA.S_oeis_a187762

def H1 : Prop := ∀ n : ℕ, Even n → ∃ m : ℕ, 2 * n ≤ m ∧ ∀ j, j ≤ n → (tailSum m (2 * j + 1)).Prime

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ m : ℕ, 2 * n ≤ m ∧ ∀ j, j ≤ n → (tailSum m (2 * j + 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187762.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a187762_R1

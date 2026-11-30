import OMAStatements.S_oeis_a389523
import Mathlib

/-!
Reduction of oeis-a389523: split the practical-quadratic representation by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a389523_R1

open OMA.S_oeis_a389523

def H1 : Prop :=
  ∀ n : ℕ, Even n → ∃ x y z w : ℕ, Good x ∧ Good y ∧ Good z ∧ Good w ∧ x ≤ y ∧ z ≤ w ∧
    n = 2 * x ^ 2 + 2 * y ^ 2 + z ^ 2 + w ^ 2

def H2 : Prop :=
  ∀ n : ℕ, Odd n → ∃ x y z w : ℕ, Good x ∧ Good y ∧ Good z ∧ Good w ∧ x ≤ y ∧ z ≤ w ∧
    n = 2 * x ^ 2 + 2 * y ^ 2 + z ^ 2 + w ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389523.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a389523_R1

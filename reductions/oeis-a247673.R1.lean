import OMAStatements.S_oeis_a247673
import Mathlib

/-!
Reduction of oeis-a247673: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a247673_R1

open OMA.S_oeis_a247673

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Even n → ∃ m : ℕ, 0 < m ∧
    Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → ∃ m : ℕ, 0 < m ∧
    Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247673.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a247673_R1

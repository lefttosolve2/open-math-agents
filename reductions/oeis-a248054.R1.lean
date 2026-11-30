import OMAStatements.S_oeis_a248054
import Mathlib

/-!
Reduction of oeis-a248054: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a248054_R1

open OMA.S_oeis_a248054

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ m : ℕ, 0 < m ∧
      (m + n) ∣ ArithmeticFunction.sigma 1 (m ^ 2) + ArithmeticFunction.sigma 1 (n ^ 2)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ m : ℕ, 0 < m ∧
      (m + n) ∣ ArithmeticFunction.sigma 1 (m ^ 2) + ArithmeticFunction.sigma 1 (n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248054.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a248054_R1

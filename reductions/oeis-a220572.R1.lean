import OMAStatements.S_oeis_a220572
import Mathlib

/-!
Reduction of oeis-a220572: split x+y=2n-1 with x^18+3y^18 prime by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a220572_R1

open OMA.S_oeis_a220572

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → ∃ x y : ℕ, x + y = 2 * n - 1 ∧ (x ^ 18 + 3 * y ^ 18).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ x y : ℕ, x + y = 2 * n - 1 ∧ (x ^ 18 + 3 * y ^ 18).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220572.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a220572_R1

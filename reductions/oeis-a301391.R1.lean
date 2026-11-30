import OMAStatements.S_oeis_a301391
import Mathlib

/-!
Reduction of oeis-a301391: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a301391_R1

open OMA.S_oeis_a301391

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ x y z w : ℕ, n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ Even y ∧
    ∃ k : ℕ, (x : ℤ) ^ 2 - (6 * (y : ℤ)) ^ 2 = 4 ^ k

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ x y z w : ℕ, n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ Even y ∧
    ∃ k : ℕ, (x : ℤ) ^ 2 - (6 * (y : ℤ)) ^ 2 = 4 ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301391.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a301391_R1

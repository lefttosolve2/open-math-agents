import OMAStatements.S_oeis_a329254
import Mathlib

/-!
Reduction of oeis-a329254: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a329254_R1

open OMA.S_oeis_a329254

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329254.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a329254_R1

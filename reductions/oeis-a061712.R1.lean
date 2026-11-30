import OMAStatements.S_oeis_a061712
import Mathlib

/-!
Reduction of oeis-a061712: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a061712_R1

open OMA.S_oeis_a061712

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ p : ℕ, p.Prime ∧ hammingWeight p = n ∧ p < 2 ^ (n + 3)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ p : ℕ, p.Prime ∧ hammingWeight p = n ∧ p < 2 ^ (n + 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061712.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a061712_R1

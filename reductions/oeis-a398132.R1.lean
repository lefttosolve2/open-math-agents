import OMAStatements.S_oeis_a398132
import Mathlib

/-!
Reduction of oeis-a398132: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a398132_R1

open OMA.S_oeis_a398132

def H1 : Prop := ∀ n : ℕ, Even n → n.Prime → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, Odd n → n.Prime → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398132.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a398132_R1

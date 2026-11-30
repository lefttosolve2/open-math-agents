import OMAStatements.S_oeis_a154727
import Mathlib

/-!
Reduction of oeis-a154727: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a154727_R1

open OMA.S_oeis_a154727

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154727.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a154727_R1

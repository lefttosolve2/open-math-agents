import OMAStatements.S_oeis_a208243
import Mathlib

/-!
Reduction of oeis-a208243: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a208243_R1

open OMA.S_oeis_a208243

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208243.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a208243_R1

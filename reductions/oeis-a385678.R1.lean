import OMAStatements.S_oeis_a385678
import Mathlib

/-!
Reduction of oeis-a385678: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a385678_R1

open OMA.S_oeis_a385678

def H1 : Prop := ∀ n : ℕ, 5 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧ Irreducible (totientPoly n p)

def H2 : Prop := ∀ n : ℕ, 5 < n → Odd n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧ Irreducible (totientPoly n p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385678.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a385678_R1

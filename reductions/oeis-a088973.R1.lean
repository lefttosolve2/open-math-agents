import OMAStatements.S_oeis_a088973
import Mathlib

/-!
Reduction of oeis-a088973: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a088973_R1

open OMA.S_oeis_a088973

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ pips4 n ≤ p ∧ p + 2 ≤ pips4 (n + 1)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ pips4 n ≤ p ∧ p + 2 ≤ pips4 (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088973.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a088973_R1

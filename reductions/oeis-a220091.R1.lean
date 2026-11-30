import OMAStatements.S_oeis_a220091
import Mathlib

/-!
Reduction of oeis-a220091: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a220091_R1

open OMA.S_oeis_a220091

def H1 : Prop := ∀ n : ℕ, Even n → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧
      n = p + q + (n % 2) * q

def H2 : Prop := ∀ n : ℕ, Odd n → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧
      n = p + q + (n % 2) * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220091.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a220091_R1

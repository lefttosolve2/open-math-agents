import OMAStatements.S_oeis_a378143
import Mathlib

/-!
Reduction of oeis-a378143: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a378143_R1

open OMA.S_oeis_a378143

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∀ m : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q = (2 * p) ^ (2 ^ n) + 1} m → m % 10 = 7

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∀ m : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q = (2 * p) ^ (2 ^ n) + 1} m → m % 10 = 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378143.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a378143_R1

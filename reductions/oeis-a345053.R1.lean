import OMAStatements.S_oeis_a345053
import Mathlib

/-!
Reduction of oeis-a345053: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a345053_R1

open OMA.S_oeis_a345053

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → b n = 0 → (∃ i : ℕ, n = 2 ^ i) ∨
    (∃ i p : ℕ, p.Prime ∧ n = 2 ^ i * p) ∨
    (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n = 2 ^ i * p * q) ∨
    (∃ p : ℕ, p.Prime ∧ n = 7 ^ 2 * p)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → b n = 0 → (∃ i : ℕ, n = 2 ^ i) ∨
    (∃ i p : ℕ, p.Prime ∧ n = 2 ^ i * p) ∨
    (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n = 2 ^ i * p * q) ∨
    (∃ p : ℕ, p.Prime ∧ n = 7 ^ 2 * p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345053.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a345053_R1

import OMAStatements.S_oeis_a235343
import Mathlib

/-!
Reduction of oeis-a235343: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a235343_R1

open OMA.S_oeis_a235343

def H1 : Prop := ∀ n : ℕ, 60 ≤ n → Even n → ∃ k f : ℕ, 0 < k ∧ k < n ∧ 4 * f = 4 * Nat.totient k + Nat.totient (n - k) ∧
    (f - 1).Prime ∧ (f + 1).Prime ∧ (q f + 1).Prime

def H2 : Prop := ∀ n : ℕ, 60 ≤ n → Odd n → ∃ k f : ℕ, 0 < k ∧ k < n ∧ 4 * f = 4 * Nat.totient k + Nat.totient (n - k) ∧
    (f - 1).Prime ∧ (f + 1).Prime ∧ (q f + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235343.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a235343_R1

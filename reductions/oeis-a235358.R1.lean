import OMAStatements.S_oeis_a235358
import Mathlib

/-!
Reduction of oeis-a235358: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a235358_R1

open OMA.S_oeis_a235358

def H1 : Prop := ∀ n : ℕ, 1234 < n → Even n → ∃ k g : ℕ, 0 < k ∧ k < n ∧
    8 * g = 8 * Nat.totient k + Nat.totient (n - k) ∧
    (g - 1).Prime ∧ (g + 1).Prime ∧ (q g - 1).Prime

def H2 : Prop := ∀ n : ℕ, 1234 < n → Odd n → ∃ k g : ℕ, 0 < k ∧ k < n ∧
    8 * g = 8 * Nat.totient k + Nat.totient (n - k) ∧
    (g - 1).Prime ∧ (g + 1).Prime ∧ (q g - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235358.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a235358_R1

import OMAStatements.S_oeis_a236417
import Mathlib

/-!
Reduction of oeis-a236417: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236417_R1

open OMA.S_oeis_a236417

def H1 : Prop := ∀ n : ℕ, 98 < n → Even n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    12 * p = 6 * Nat.totient k + Nat.totient (n - k) + 12 ∧ p.Prime ∧ (r p).Prime

def H2 : Prop := ∀ n : ℕ, 98 < n → Odd n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    12 * p = 6 * Nat.totient k + Nat.totient (n - k) + 12 ∧ p.Prime ∧ (r p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236417.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236417_R1

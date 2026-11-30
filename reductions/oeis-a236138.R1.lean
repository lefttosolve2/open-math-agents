import OMAStatements.S_oeis_a236138
import Mathlib

/-!
Reduction of oeis-a236138: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236138_R1

open OMA.S_oeis_a236138

def H1 : Prop := ∀ n : ℕ, 73 < n → Even n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    3 * (p + 1) = 3 * Nat.totient k + Nat.totient (n - k) ∧ p.Prime ∧
    (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime

def H2 : Prop := ∀ n : ℕ, 73 < n → Odd n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    3 * (p + 1) = 3 * Nat.totient k + Nat.totient (n - k) ∧ p.Prime ∧
    (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236138.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236138_R1

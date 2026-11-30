import OMAStatements.S_oeis_a236419
import Mathlib

/-!
Reduction of oeis-a236419: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236419_R1

open OMA.S_oeis_a236419

def H1 : Prop := ∀ n : ℕ, 127 < n → Even n → ∃ k s : ℕ, 0 < k ∧ k < n ∧
    6 * s = 6 * Nat.totient k + Nat.totient (n - k) + 6 ∧ s.Prime ∧ (pt s + q s).Prime

def H2 : Prop := ∀ n : ℕ, 127 < n → Odd n → ∃ k s : ℕ, 0 < k ∧ k < n ∧
    6 * s = 6 * Nat.totient k + Nat.totient (n - k) + 6 ∧ s.Prime ∧ (pt s + q s).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236419.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236419_R1

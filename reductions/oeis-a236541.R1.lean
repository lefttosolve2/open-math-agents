import OMAStatements.S_oeis_a236541
import Mathlib

/-!
Reduction of oeis-a236541: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236541_R1

open OMA.S_oeis_a236541

def H1 : Prop := ∀ n : ℕ, 31 < n → Even n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = 2 * n ∧
      (prime k + m).Prime ∧ (k + prime m).Prime

def H2 : Prop := ∀ n : ℕ, 31 < n → Odd n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = 2 * n ∧
      (prime k + m).Prime ∧ (k + prime m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236541.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236541_R1

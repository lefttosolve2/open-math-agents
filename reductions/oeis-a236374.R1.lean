import OMAStatements.S_oeis_a236374
import Mathlib

/-!
Reduction of oeis-a236374: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236374_R1

open OMA.S_oeis_a236374

def H1 : Prop := ∀ n : ℕ, 31 < n → Even n → ∃ k, 0 < k ∧ k < n ∧ Good n k

def H2 : Prop := ∀ n : ℕ, 31 < n → Odd n → ∃ k, 0 < k ∧ k < n ∧ Good n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236374.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236374_R1

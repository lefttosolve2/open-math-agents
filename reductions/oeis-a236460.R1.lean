import OMAStatements.S_oeis_a236460
import Mathlib

/-!
Reduction of oeis-a236460: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236460_R1

open OMA.S_oeis_a236460

def H1 : Prop := ∀ n : ℕ, 211 < n → Even n → ∃ k m : ℕ, Counted n k m

def H2 : Prop := ∀ n : ℕ, 211 < n → Odd n → ∃ k m : ℕ, Counted n k m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236460.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236460_R1

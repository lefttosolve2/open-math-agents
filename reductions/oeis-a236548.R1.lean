import OMAStatements.S_oeis_a236548
import Mathlib

/-!
Reduction of oeis-a236548: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236548_R1

open OMA.S_oeis_a236548

def H1 : Prop := ∀ n : ℕ, 100 < n → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 100 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236548.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236548_R1

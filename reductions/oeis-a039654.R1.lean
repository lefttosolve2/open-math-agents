import OMAStatements.S_oeis_a039654
import Mathlib

/-!
Reduction of oeis-a039654: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a039654_R1

open OMA.S_oeis_a039654

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ k : ℕ, (f^[k] n).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ k : ℕ, (f^[k] n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a039654.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a039654_R1

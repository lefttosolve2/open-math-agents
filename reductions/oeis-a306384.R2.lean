import OMAStatements.S_oeis_a306384
import Mathlib

/-!
Reduction of oeis-a306384.R2: split double-and-delete dynamics by parity.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a306384_R2

open OMA.S_oeis_a306384

/-- Even starts. -/
def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, f^[k] n = 0 ∨ f^[k] n = 1 ∨ f^[k] n = 5

/-- Odd starts. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, f^[k] n = 0 ∨ f^[k] n = 1 ∨ f^[k] n = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306384.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a306384_R2

import OMAStatements.S_oeis_a066437
import Mathlib

/-!
Reduction of oeis-a066437: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a066437_R1

open OMA.S_oeis_a066437

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug n k ≤ B

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug n k ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066437.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a066437_R1

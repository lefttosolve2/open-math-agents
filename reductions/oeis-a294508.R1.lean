import OMAStatements.S_oeis_a294508
import Mathlib

/-!
Reduction of oeis-a294508: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a294508_R1

open OMA.S_oeis_a294508

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 5 → Even n → ∀ M : ℕ, n < M → rowMin n ≤ (f n M : WithTop ℤ)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 5 → Odd n → ∀ M : ℕ, n < M → rowMin n ≤ (f n M : WithTop ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294508.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a294508_R1

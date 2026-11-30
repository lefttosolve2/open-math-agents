import OMAStatements.S_oeis_a265433
import Mathlib

/-!
Reduction of oeis-a265433: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a265433_R1

open OMA.S_oeis_a265433

def H1 : Prop := ∀ n : ℕ, 4 < n → n % 3 ≠ 0 → Even n → a n = 0 → (S n).Nonempty ∧ ∀ p ∈ S n, ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 4

def H2 : Prop := ∀ n : ℕ, 4 < n → n % 3 ≠ 0 → Odd n → a n = 0 → (S n).Nonempty ∧ ∀ p ∈ S n, ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265433.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a265433_R1

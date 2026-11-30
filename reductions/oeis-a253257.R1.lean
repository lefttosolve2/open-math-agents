import OMAStatements.S_oeis_a253257
import Mathlib

/-!
Reduction of oeis-a253257: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a253257_R1

open OMA.S_oeis_a253257

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, 1 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (k * n - 1) = p ^ 2 - 2

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (k * n - 1) = p ^ 2 - 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253257.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a253257_R1

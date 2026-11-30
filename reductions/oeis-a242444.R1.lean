import OMAStatements.S_oeis_a242444
import Mathlib

/-!
Reduction of oeis-a242444: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a242444_R1

open OMA.S_oeis_a242444

def H1 : Prop := ∀ n : ℕ, 1848 < n → Even n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop := ∀ n : ℕ, 1848 < n → Odd n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242444.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a242444_R1

import OMAStatements.S_oeis_a281229
import Mathlib

/-!
Reduction of oeis-a281229: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a281229_R1

open OMA.S_oeis_a281229

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ x y : ℕ, x ≤ y ∧ Nat.gcd x y = 1 ∧ x + y = n ∧
    ∀ u v : ℕ, u ≤ v → u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2 → u = x ∧ v = y

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ x y : ℕ, x ≤ y ∧ Nat.gcd x y = 1 ∧ x + y = n ∧
    ∀ u v : ℕ, u ≤ v → u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2 → u = x ∧ v = y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281229.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a281229_R1

import OMAStatements.S_oeis_a273488
import Mathlib

/-!
Reduction of oeis-a273488: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a273488_R1

open OMA.S_oeis_a273488

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∀ r : ℕ, r < n → ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∀ r : ℕ, r < n → ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273488.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a273488_R1

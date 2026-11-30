import OMAStatements.S_oeis_a210681
import Mathlib

/-!
Reduction of oeis-a210681: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a210681_R1

open OMA.S_oeis_a210681

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → ∃ p q r : ℕ, p ≤ q ∧ 2 * n = p + q + r ∧
    p.Prime ∧ q.Prime ∧ (r - 1).Prime ∧ (r + 1).Prime ∧
    IsPractical (p - 1) ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) ∧ IsPractical (q + 1) ∧
    IsPractical r

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → ∃ p q r : ℕ, p ≤ q ∧ 2 * n = p + q + r ∧
    p.Prime ∧ q.Prime ∧ (r - 1).Prime ∧ (r + 1).Prime ∧
    IsPractical (p - 1) ∧ IsPractical (p + 1) ∧ IsPractical (q - 1) ∧ IsPractical (q + 1) ∧
    IsPractical r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210681.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a210681_R1

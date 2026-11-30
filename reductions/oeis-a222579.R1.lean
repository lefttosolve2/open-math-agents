import OMAStatements.S_oeis_a222579
import Mathlib

/-!
Reduction of oeis-a222579: split the practical-number alternating-sum
representation by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a222579_R1

open OMA.S_oeis_a222579

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ IsPractical (p m + 1) ∧
    IsPractical (p k - 1) ∧ altSum k m = (n : ℤ) ∧ p m ≤ 3 * n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ IsPractical (p m + 1) ∧
    IsPractical (p k - 1) ∧ altSum k m = (n : ℤ) ∧ p m ≤ 3 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222579.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a222579_R1

import OMAStatements.S_oeis_a390795
import Mathlib

/-!
Reduction of oeis-a390795: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a390795_R1

open OMA.S_oeis_a390795

def H1 : Prop := ∀ n : ℕ, Even n → ∃ p x y z : ℕ, (p = 1 ∨ (p.Prime ∧ Odd p)) ∧
    InPracticalHalves x ∧ InPracticalHalves y ∧ InPracticalHalves z ∧
    n = ((p - 1) / 2) ^ 4 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ p x y z : ℕ, (p = 1 ∨ (p.Prime ∧ Odd p)) ∧
    InPracticalHalves x ∧ InPracticalHalves y ∧ InPracticalHalves z ∧
    n = ((p - 1) / 2) ^ 4 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390795.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a390795_R1

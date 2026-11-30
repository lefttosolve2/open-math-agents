import OMAStatements.S_oeis_a212490
import Mathlib

/-!
Reduction of oeis-a212490: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a212490_R1

open OMA.S_oeis_a212490

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, 1 < m ∧ solCount m = n ∧
      m ≤ 2 ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, perfectNum k

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, 1 < m ∧ solCount m = n ∧
      m ≤ 2 ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, perfectNum k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212490.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a212490_R1

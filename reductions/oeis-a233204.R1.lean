import OMAStatements.S_oeis_a233204
import Mathlib

/-!
Reduction of oeis-a233204: split the Goldbach-like existence by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a233204_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → Even n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧
    (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3 < n → Odd n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧
    (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233204.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a233204_R1

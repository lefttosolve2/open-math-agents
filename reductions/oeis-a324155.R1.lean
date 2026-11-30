import OMAStatements.S_oeis_a324155
import Mathlib

/-!
Reduction of oeis-a324155: split the base-n form of a(n) by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a324155_R1

open OMA.S_oeis_a324155

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ k m j : ℕ, 1 < m ∧ 0 < k ∧ k < n ∧
    j < (n ^ (m + 1) - 1) / (n - 1) - n ^ m ∧ a n = k * n ^ m + j

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ∃ k m j : ℕ, 1 < m ∧ 0 < k ∧ k < n ∧
    j < (n ^ (m + 1) - 1) / (n - 1) - n ^ m ∧ a n = k * n ^ m + j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324155.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a324155_R1

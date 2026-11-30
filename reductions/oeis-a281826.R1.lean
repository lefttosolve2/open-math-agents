import OMAStatements.S_oeis_a281826
import Mathlib

/-!
Reduction of oeis-a281826: split the cubic+partition representation by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a281826_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    ∃ x y z k : ℕ, 0 < k ∧ n = x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + Fintype.card (Nat.Partition k)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ∃ x y z k : ℕ, 0 < k ∧ n = x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + Fintype.card (Nat.Partition k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281826.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a281826_R1

import OMAStatements.S_oeis_a239701
import Mathlib

/-!
Reduction of oeis-a239701: split the strict-partition-plus-k-prime claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a239701_R1

open OMA.S_oeis_a239701

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (strictPartitionNumber n + k)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (strictPartitionNumber n + k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239701.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a239701_R1

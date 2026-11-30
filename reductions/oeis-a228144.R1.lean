import OMAStatements.S_oeis_a228144
import Mathlib

/-!
Reduction of oeis-a228144: split digit-prime existence by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a228144_R1

open OMA.S_oeis_a228144

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n →
    ∃ k j m : ℕ, n < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
      (j * 10 ^ k + m * 10 ^ n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    ∃ k j m : ℕ, n < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
      (j * 10 ^ k + m * 10 ^ n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228144.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a228144_R1

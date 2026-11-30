import OMAStatements.S_oeis_a392684
import Mathlib

/-!
Reduction of oeis-a392684: split the LCM-product representation by parity of k.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a392684_R1

open OMA.S_oeis_a392684

def H1 : Prop :=
  ∀ k : ℕ, 2 < k → Even k → ∀ n : ℕ, 2 ^ k - 2 ≤ n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t + j)

def H2 : Prop :=
  ∀ k : ℕ, 2 < k → Odd k → ∀ n : ℕ, 2 ^ k - 2 ≤ n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t + j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392684.main := by
  intro he ho k hk
  rcases Nat.even_or_odd k with h | h
  · exact he k hk h
  · exact ho k hk h

end OMA.R_oeis_a392684_R1

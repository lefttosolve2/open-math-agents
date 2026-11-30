import OMAStatements.S_oeis_a389525
import Mathlib

/-!
Reduction of oeis-a389525: split Sun's four-prime representation by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a389525_R2

open OMA.S_oeis_a389525

def H1 : Prop :=
  ∀ n : ℕ, 3200 < n → Even n → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 3200 < n → Odd n → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389525.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a389525_R2

import OMAStatements.S_oeis_a212223
import Mathlib

/-!
Reduction of oeis-a212223: split non-termination by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a212223_R1

open OMA.S_oeis_a212223

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, 1 < m ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ Nat.nth Nat.Prime (n - 1) →
      q ≤ Nat.nth Nat.Prime (n - 1) →
      (Nat.digits p m).sum = (Nat.digits q m).sum

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, 1 < m ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ Nat.nth Nat.Prime (n - 1) →
      q ≤ Nat.nth Nat.Prime (n - 1) →
      (Nat.digits p m).sum = (Nat.digits q m).sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212223.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a212223_R1

import OMAStatements.S_oeis_a086552
import Mathlib

/-!
Reduction of oeis-a086552: split existence of x with τ(x)/τ(x-1) = n by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a086552_R1

open OMA.S_oeis_a086552

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → ∃ x : ℕ, 2 ≤ x ∧
    x.divisors.card = n * (x - 1).divisors.card

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ x : ℕ, 2 ≤ x ∧
    x.divisors.card = n * (x - 1).divisors.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086552.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a086552_R1

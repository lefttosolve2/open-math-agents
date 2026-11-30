import OMAStatements.S_oeis_a247602
import Mathlib

/-!
Reduction of oeis-a247602: split the π(mn)=φ(m+n) existence claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a247602_R2

open OMA.S_oeis_a247602

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = Nat.totient (m + n)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = Nat.totient (m + n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247602.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a247602_R2

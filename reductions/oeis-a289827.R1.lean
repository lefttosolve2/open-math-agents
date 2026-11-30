import OMAStatements.S_oeis_a289827
import Mathlib

/-!
Reduction of oeis-a289827: split the maximal-prime-counting-additive claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a289827_R1

open OMA.S_oeis_a289827

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Even n → ∀ m : ℕ,
    IsGreatest {k : ℕ | k ≤ n ∧
      Nat.primeCounting (k + n) = Nat.primeCounting k + Nat.primeCounting n} m →
    m ∈ ({1, 2, 4, 10} : Finset ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ∀ m : ℕ,
    IsGreatest {k : ℕ | k ≤ n ∧
      Nat.primeCounting (k + n) = Nat.primeCounting k + Nat.primeCounting n} m →
    m ∈ ({1, 2, 4, 10} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289827.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a289827_R1

import OMAStatements.S_oeis_a272575
import Mathlib

/-!
Reduction of oeis-a272575: split the Fibonacci perfect-power set equality into
the two inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a272575_R1

open OMA.S_oeis_a272575

def H1 : Prop :=
  {m : ℕ | IsPerfectPower m ∧ ∃ i j : ℕ, Nat.fib i + Nat.fib j = m} ⊆
    ({1, 4, 8, 9, 16, 36, 144, 1000, 1600, 14930496} : Set ℕ)

def H2 : Prop :=
  ({1, 4, 8, 9, 16, 36, 144, 1000, 1600, 14930496} : Set ℕ) ⊆
    {m : ℕ | IsPerfectPower m ∧ ∃ i j : ℕ, Nat.fib i + Nat.fib j = m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272575.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a272575_R1

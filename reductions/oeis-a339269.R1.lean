import OMAStatements.S_oeis_a339269
import Mathlib

/-!
Reduction of oeis-a339269: split the prime-sum big-omega claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a339269_R1

open OMA.S_oeis_a339269

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ i : ℕ,
    (∑ j ∈ Finset.range n, Nat.nth Nat.Prime (i + j)).primeFactorsList.length = n

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → ∃ i : ℕ,
    (∑ j ∈ Finset.range n, Nat.nth Nat.Prime (i + j)).primeFactorsList.length = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339269.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a339269_R1

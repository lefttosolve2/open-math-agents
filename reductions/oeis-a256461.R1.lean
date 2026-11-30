import OMAStatements.S_oeis_a256461
import Mathlib

/-!
Reduction of oeis-a256461: split existence of a prime Yellowstone partial sum by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a256461_R1

open OMA.S_oeis_a256461

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, (∑ i ∈ Finset.range (k + 1), Y (n + i)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, (∑ i ∈ Finset.range (k + 1), Y (n + i)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256461.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a256461_R1

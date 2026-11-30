import OMAStatements.S_oeis_a342031
import Mathlib

/-!
Reduction of oeis-a342031: split the six-consecutive DistinctExps prohibition by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a342031_R1

open OMA.S_oeis_a342031

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ¬ ∀ i : ℕ, i < 6 → DistinctExps (n + i)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ¬ ∀ i : ℕ, i < 6 → DistinctExps (n + i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342031.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a342031_R1

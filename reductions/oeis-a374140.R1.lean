import OMAStatements.S_oeis_a374140
import Mathlib

/-!
Reduction of oeis-a374140: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a374140_R1

open OMA.S_oeis_a374140

def H1 : Prop := ∀ n : ℕ, Even n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

def H2 : Prop := ∀ n : ℕ, Odd n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374140.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a374140_R1

import OMAStatements.S_oeis_a242720
import Mathlib

/-!
Reduction of oeis-a242720: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a242720_R1

open OMA.S_oeis_a242720

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ ¬ ((k - 3).Prime ∧ (k - 1).Prime) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ ¬ ((k - 3).Prime ∧ (k - 1).Prime) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242720.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a242720_R1

import OMAStatements.S_oeis_a322099
import Mathlib

/-!
Reduction of oeis-a322099: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a322099_R1

open OMA.S_oeis_a322099

def H1 : Prop := ∀ n : ℕ, 7 < n → Even n → ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    ∑ k ∈ Finset.range (n - 1),
      (1 : ℚ) / ((value f k : ℚ) ^ 2 - (value f (k + 1) : ℚ) ^ 2) = 0

def H2 : Prop := ∀ n : ℕ, 7 < n → Odd n → ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    ∑ k ∈ Finset.range (n - 1),
      (1 : ℚ) / ((value f k : ℚ) ^ 2 - (value f (k + 1) : ℚ) ^ 2) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322099.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a322099_R1

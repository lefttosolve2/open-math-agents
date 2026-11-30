import OMAStatements.S_oeis_a386850
import Mathlib

/-!
Reduction of oeis-a386850: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a386850_R1

open OMA.S_oeis_a386850

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386850.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a386850_R1

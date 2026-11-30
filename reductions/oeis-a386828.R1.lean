import OMAStatements.S_oeis_a386828
import Mathlib

/-!
Reduction of oeis-a386828: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a386828_R1

open OMA.S_oeis_a386828

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n ^ 2 + 1 ∧
    Irreducible (∑ k ∈ Finset.Icc 1 n,
      Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Polynomial.X ^ (n - k))

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n ^ 2 + 1 ∧
    Irreducible (∑ k ∈ Finset.Icc 1 n,
      Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Polynomial.X ^ (n - k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386828.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a386828_R1

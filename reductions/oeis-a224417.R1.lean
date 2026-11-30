import OMAStatements.S_oeis_a224417
import Mathlib

/-!
Reduction of oeis-a224417: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a224417_R1

open OMA.S_oeis_a224417

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ q : ℕ, q.Prime ∧ q + 1 < 4 * n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.bell k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ q : ℕ, q.Prime ∧ q + 1 < 4 * n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.bell k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224417.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a224417_R1

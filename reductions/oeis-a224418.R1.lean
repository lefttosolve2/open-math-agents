import OMAStatements.S_oeis_a224418
import Mathlib

/-!
Reduction of oeis-a224418: split the irreducible partition-polynomial claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a224418_R1

open OMA.S_oeis_a224418

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Even n → ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224418.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a224418_R1

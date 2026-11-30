import OMAStatements.S_oeis_a090904
import Mathlib

/-!
Reduction of oeis-a090904: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a090904_R1

open OMA.S_oeis_a090904

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ∈ Finset.Icc (firstTerm (n - 1)) (lastTerm (n - 1)) ∧
      (∀ q ∈ Finset.Icc (firstTerm (n - 1)) (lastTerm (n - 1)), q.Prime → q ≤ p) ∧
      lastTerm n = 2 * p

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → ∃ p : ℕ, p.Prime ∧ p ∈ Finset.Icc (firstTerm (n - 1)) (lastTerm (n - 1)) ∧
      (∀ q ∈ Finset.Icc (firstTerm (n - 1)) (lastTerm (n - 1)), q.Prime → q ≤ p) ∧
      lastTerm n = 2 * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090904.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a090904_R1

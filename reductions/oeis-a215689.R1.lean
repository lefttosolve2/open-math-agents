import OMAStatements.S_oeis_a215689
import Mathlib

/-!
Reduction of oeis-a215689: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a215689_R1

open OMA.S_oeis_a215689

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, IsSquare (f k) ∧
    (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, IsSquare (f k) ∧
    (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215689.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a215689_R1

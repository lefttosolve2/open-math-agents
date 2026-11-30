import OMAStatements.S_oeis_a271910
import Mathlib

/-!
Reduction of oeis-a271910: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a271910_R1

open OMA.S_oeis_a271910

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (T n k : ℤ) = 2 * T n (k - 1) - 2 * T n (k - 3) + T n (k - 4)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (T n k : ℤ) = 2 * T n (k - 1) - 2 * T n (k - 3) + T n (k - 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271910.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a271910_R1

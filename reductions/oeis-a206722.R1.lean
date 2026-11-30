import OMAStatements.S_oeis_a206722
import Mathlib

/-!
Reduction of oeis-a206722: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a206722_R1

open OMA.S_oeis_a206722

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ((p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) < (p n : ℝ) ^ (1 / (n : ℝ))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ((p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) < (p n : ℝ) ^ (1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206722.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a206722_R1

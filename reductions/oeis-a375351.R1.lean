import OMAStatements.S_oeis_a375351
import Mathlib

/-!
Reduction of oeis-a375351: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a375351_R1

open OMA.S_oeis_a375351

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
    ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ m : ℕ, 1 < m ∧ Squarefree m ∧
    ∏ p ∈ m.primeFactors, (((p : ℚ) + 4) / ((p : ℚ) + 2)) = (2 * (n : ℚ) + 1) / (2 * n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375351.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a375351_R1

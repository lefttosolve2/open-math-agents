import OMAStatements.S_oeis_a254690
import Mathlib

/-!
Reduction of oeis-a254690: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a254690_R1

open OMA.S_oeis_a254690

def H1 : Prop := ∀ n : ℕ, 7 ≤ n → Even n → ∃ p₁ p₂ r : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
      r.Prime ∧ (r + 6).Prime ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n → ∃ p₁ p₂ r : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
      r.Prime ∧ (r + 6).Prime ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254690.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a254690_R1

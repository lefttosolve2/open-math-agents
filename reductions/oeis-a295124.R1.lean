import OMAStatements.S_oeis_a295124
import Mathlib

/-!
Reduction of oeis-a295124: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a295124_R1

open OMA.S_oeis_a295124

def H1 : Prop := ∀ n : ℕ, 0 ≤ n → Even n → ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length = n ∧
    ∀ d : ℕ, d ∣ k → (2 * d + k / d).Prime

def H2 : Prop := ∀ n : ℕ, 0 ≤ n → Odd n → ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length = n ∧
    ∀ d : ℕ, d ∣ k → (2 * d + k / d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295124.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a295124_R1

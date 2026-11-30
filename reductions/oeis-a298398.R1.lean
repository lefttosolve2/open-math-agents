import OMAStatements.S_oeis_a298398
import Mathlib

/-!
Reduction of oeis-a298398: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a298398_R1

open OMA.S_oeis_a298398

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ b : ℕ, Odd b ∧ 1 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ (b ^ (2 * n) + 1) / 2 → p % (2 * n) = 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ b : ℕ, Odd b ∧ 1 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ (b ^ (2 * n) + 1) / 2 → p % (2 * n) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298398.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a298398_R1

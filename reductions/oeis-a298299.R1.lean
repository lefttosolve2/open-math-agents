import OMAStatements.S_oeis_a298299
import Mathlib

/-!
Reduction of oeis-a298299: split existence of b by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a298299_R1

open OMA.S_oeis_a298299

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → ∃ b : ℕ, 0 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ b ^ (2 * n) + 1 → p % (2 * n) = 1

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n → ∃ b : ℕ, 0 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ b ^ (2 * n) + 1 → p % (2 * n) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298299.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a298299_R1

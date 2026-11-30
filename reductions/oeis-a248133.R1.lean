import OMAStatements.S_oeis_a248133
import Mathlib

/-!
Reduction of oeis-a248133: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a248133_R1

open OMA.S_oeis_a248133

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (∃ m : ℕ, 0 < m ∧ m + n ∣ T m + T n) ∧
    (n ≠ 274 → ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 - n + 1 ∧ m + n ∣ T m + T n)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (∃ m : ℕ, 0 < m ∧ m + n ∣ T m + T n) ∧
    (n ≠ 274 → ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 - n + 1 ∧ m + n ∣ T m + T n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248133.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a248133_R1

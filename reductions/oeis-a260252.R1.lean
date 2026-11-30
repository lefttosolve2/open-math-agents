import OMAStatements.S_oeis_a260252
import Mathlib

/-!
Reduction of oeis-a260252: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a260252_R1

open OMA.S_oeis_a260252

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ r : ℚ, 0 < r → ¬ (1 < n ∧ r = 1 ∧ s ≠ t) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        r = ((Nat.nth Nat.Prime (p * n - 1) : ℚ) + s) / ((Nat.nth Nat.Prime (q * n - 1) : ℚ) + t)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ r : ℚ, 0 < r → ¬ (1 < n ∧ r = 1 ∧ s ≠ t) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        r = ((Nat.nth Nat.Prime (p * n - 1) : ℚ) + s) / ((Nat.nth Nat.Prime (q * n - 1) : ℚ) + t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260252.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a260252_R1

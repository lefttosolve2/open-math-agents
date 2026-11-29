import OMAReductions.R_oeis_a059998_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a059998.R1.H2.R1.H2: split the n > 6000 ternary-prime tail by n mod 3.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a059998_R1_H2_R1_H2_R1

/-- The class n ≡ 0 (mod 3), n > 6000. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → 6000 < n → n % 3 = 0 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- The class n ≡ 1 (mod 3), n > 6000. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 6000 < n → n % 3 = 1 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- The class n ≡ 2 (mod 3), n > 6000. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → 6000 < n → n % 3 = 2 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a059998_R1_H2_R1.H2 := by
  intro h0 h1 h2 n hn hn6
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h
  · exact h0 n hn hn6 h
  · exact h1 n hn hn6 h
  · exact h2 n hn hn6 h

end OMA.R_oeis_a059998_R1_H2_R1_H2_R1
